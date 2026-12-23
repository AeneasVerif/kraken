module
public import KrakenSDM.Proofs.DecodeVex

open Kraken.X64
open KrakenSDM KrakenSDM.Spec
/-!
# The EVEX prefix decoder

`Decode_EVEX_Prefix` (translated) on the payload the encoder will emit for Kraken's EVEX
instructions: no fault and no state change, with the resulting context and map stated exactly
(`Decode_EVEX_Prefix_run`). The decoder reads `CPUID.APX_F` (`St.cpuidApxF`), which `Inv` leaves
unconstrained; the lemma covers both values, so no `Inv` clause is needed: without APX, `P0[3]`
must be 0; with APX, the payload's APX fields (`B4`, `X4`, `dfv`, `nd`, `scc`, `nf`) are decoded as
well, and `U = 1` is legal either way.

Then, as `Proofs/DecodeVex.lean` for VEX: the prefix stage on the encoder's EVEX prefix
(`Decode_Prefixes_run_evex`, context `ctxE`), `decodeForm` on an EVEX encoding
(`decodeForm_run_evex`, giving `Enc.decodeE`), the encoder's EVEX rows laid out so (`evexRow_fits`,
`EvexLayout`), the spec's step on the encoder's fields (`Sdm.run_eq_evex`, `Sdm.runAtE`), and
`matches_of_stepEvex` and `matches_of_faultEvex`.
-/

@[expose] public section
namespace KrakenSDM.Spec

/-- The context `Decode_EVEX_Prefix` builds from `c` and the payload bytes `P0 P1 P2`
(`b1 b2 b3`), with `CPUID.APX_F = apx`, before the operand size. -/
def evexCtx0 (c : Instruction_Context) (b1 b2 b3 : BitVec 8) (apx : Bool) : Instruction_Context :=
  let byte1 : Bits := ⟨8, b1⟩
  let byte2 : Bits := ⟨8, b2⟩
  let byte3 : Bits := ⟨8, b3⟩
  let c := c.set_evex_prefix_present true
  let c := c.set_rex_r3 (Logic.not (Sliceable.slice byte1 7 1))
  let c := c.set_rex_x3 (Logic.not (Sliceable.slice byte1 6 1))
  let c := c.set_rex_b3 (Logic.not (Sliceable.slice byte1 5 1))
  let c := c.set_rex_r4 (Logic.not (Sliceable.slice byte1 4 1))
  let c := c.set_rex_w (Sliceable.slice byte2 7 1)
  let c := c.set_vvvv (Logic.not (Sliceable.slice byte2 3 4))
  let c := c.set_evex_u (Sliceable.slice byte2 2 1)
  let c := c.set_vex_pp (Sliceable.slice byte2 0 2)
  let c := c.set_evex_z (Sliceable.slice byte3 7 1)
  let c := c.set_evex_LLRC (Sliceable.slice byte3 5 2)
  let c := c.set_vex_LL (Sliceable.slice byte3 5 2)
  let c := c.set_evex_b (Sliceable.slice byte3 4 1)
  let c := c.set_evex_v4 (Logic.not (Sliceable.slice byte3 3 1))
  let c := c.set_evex_aaa (Sliceable.slice byte3 0 3)
  if apx then
    let c := c.set_rex_b4 (Sliceable.slice byte1 3 1)
    let c := c.set_rex_x4 (Logic.not (Sliceable.slice byte2 2 1))
    let c := c.set_evex_dfv (Sliceable.slice byte2 3 4)
    let c := c.set_evex_nd (Sliceable.slice byte3 4 1)
    let c := c.set_evex_scc (Sliceable.slice byte3 0 4)
    c.set_evex_nf (Sliceable.slice byte3 2 1)
  else c

/-- The operand size `Operand_Size` gives in 64-bit mode for an EVEX context without a `66`. -/
def evexOsz (c : Instruction_Context) : Int :=
  if IsaEq.eq c.rex_w (Isa.bv 1 0) then (if IsaEq.eq c.vex_pp (Isa.bv 2 1) then 16 else 32) else 64

/-- `Decode_EVEX_Prefix`'s map from `P0[2:0]`. -/
def evexMap (b1 : BitVec 8) : Instruction_Map :=
  let t0 := Sliceable.slice (⟨8, b1⟩ : Bits) 0 3
  if IsaEq.eq t0 (Isa.bv 3 1) then .Map_EVEX_1
  else if IsaEq.eq t0 (Isa.bv 3 2) then .Map_EVEX_2
  else if IsaEq.eq t0 (Isa.bv 3 3) then .Map_EVEX_3
  else if IsaEq.eq t0 (Isa.bv 3 4) then .Map_EVEX_4
  else if IsaEq.eq t0 (Isa.bv 3 5) then .Map_EVEX_5
  else if IsaEq.eq t0 (Isa.bv 3 6) then .Map_EVEX_6
  else if IsaEq.eq t0 (Isa.bv 3 7) then .Map_EVEX_7
  else .Map_Invalid

/-- `evexCtx0` as one structure update. -/
theorem evexCtx0_flat (c : Instruction_Context) (b1 b2 b3 : BitVec 8) (apx : Bool) :
    evexCtx0 c b1 b2 b3 apx =
      { c with
        evex_prefix_present := true,
        rex_r3 := Logic.not (Sliceable.slice (⟨8, b1⟩ : Bits) 7 1),
        rex_x3 := Logic.not (Sliceable.slice (⟨8, b1⟩ : Bits) 6 1),
        rex_b3 := Logic.not (Sliceable.slice (⟨8, b1⟩ : Bits) 5 1),
        rex_r4 := Logic.not (Sliceable.slice (⟨8, b1⟩ : Bits) 4 1),
        rex_w := Sliceable.slice (⟨8, b2⟩ : Bits) 7 1,
        vvvv := Logic.not (Sliceable.slice (⟨8, b2⟩ : Bits) 3 4),
        evex_u := Sliceable.slice (⟨8, b2⟩ : Bits) 2 1,
        vex_pp := Sliceable.slice (⟨8, b2⟩ : Bits) 0 2,
        evex_z := Sliceable.slice (⟨8, b3⟩ : Bits) 7 1,
        evex_LLRC := Sliceable.slice (⟨8, b3⟩ : Bits) 5 2,
        vex_LL := Sliceable.slice (⟨8, b3⟩ : Bits) 5 2,
        evex_b := Sliceable.slice (⟨8, b3⟩ : Bits) 4 1,
        evex_v4 := Logic.not (Sliceable.slice (⟨8, b3⟩ : Bits) 3 1),
        evex_aaa := Sliceable.slice (⟨8, b3⟩ : Bits) 0 3,
        rex_b4 := if apx then Sliceable.slice (⟨8, b1⟩ : Bits) 3 1 else c.rex_b4,
        rex_x4 := if apx then Logic.not (Sliceable.slice (⟨8, b2⟩ : Bits) 2 1) else c.rex_x4,
        evex_dfv := if apx then Sliceable.slice (⟨8, b2⟩ : Bits) 3 4 else c.evex_dfv,
        evex_nd := if apx then Sliceable.slice (⟨8, b3⟩ : Bits) 4 1 else c.evex_nd,
        evex_scc := if apx then Sliceable.slice (⟨8, b3⟩ : Bits) 0 4 else c.evex_scc,
        evex_nf := if apx then Sliceable.slice (⟨8, b3⟩ : Bits) 2 1 else c.evex_nf } := by
  cases c; cases apx <;> rfl

/-- The first part of `Decode_EVEX_Prefix`'s context updates, as one structure update. -/
theorem setChainA (c : Instruction_Context) (a : Bool) (r3 x3 b3 r4 w vv u pp z llrc ll b v4 aaa : Bits) :
    ((((((((((((((c.set_evex_prefix_present a).set_rex_r3 r3).set_rex_x3 x3).set_rex_b3 b3).set_rex_r4 r4).set_rex_w
      w).set_vvvv vv).set_evex_u u).set_vex_pp pp).set_evex_z z).set_evex_LLRC llrc).set_vex_LL ll).set_evex_b
      b).set_evex_v4 v4).set_evex_aaa aaa =
      { c with
        evex_prefix_present := a, rex_r3 := r3, rex_x3 := x3, rex_b3 := b3, rex_r4 := r4, rex_w := w, vvvv := vv,
        evex_u := u, vex_pp := pp, evex_z := z, evex_LLRC := llrc, vex_LL := ll, evex_b := b, evex_v4 := v4,
        evex_aaa := aaa } := by
  cases c; rfl

/-- The APX part of `Decode_EVEX_Prefix`'s context updates, as one structure update. -/
theorem setChainB (c : Instruction_Context) (b4 x4 dfv nd scc nf : Bits) :
    (((((c.set_rex_b4 b4).set_rex_x4 x4).set_evex_dfv dfv).set_evex_nd nd).set_evex_scc scc).set_evex_nf nf =
      { c with rex_b4 := b4, rex_x4 := x4, evex_dfv := dfv, evex_nd := nd, evex_scc := scc, evex_nf := nf } := by
  cases c; rfl

theorem Operand_Size_evex (σ : St) (h : Inv σ) (c : Instruction_Context) (he : c.evex_prefix_present = true)
    (hosz : c.osz_prefix_present = false) : (Operand_Size c).run σ = .ok (evexOsz c, σ) := by
  simp only [Operand_Size, run_bind, In64 σ h.longMode.2 h.cs64, Outcome.bind, ite_true, he, hosz, Logic.or_bool,
    Bool.or_true, Bool.false_or, evexOsz]
  split <;> rfl

theorem ite_pure_pair {α β} (p : Prop) [Decidable p] (x : α) (a b : β) :
    (if p then (pure (x, a) : M (α × β)) else pure (x, b)) = pure (x, if p then a else b) := by
  split <;> rfl

/-- `Decode_EVEX_Prefix` on a payload with `P0[3] = 0`, `U = 1` and `z = 0`, as the encoder emits
(it also emits `b = 0` and `aaa = 0`, which the prefix decoder does not check), after no legacy
prefix, in 64-bit mode: it neither faults nor changes the state,
whether or not the processor has APX (`cpuidApxF`, which `Inv` leaves open; with APX the payload's
APX fields are decoded too). -/
theorem Decode_EVEX_Prefix_run (σ : St) (h : Inv σ) (c : Instruction_Context) (hlock : c.lock_prefix_present = false)
    (hrex : c.rex_prefix_present = false) (hosz : c.osz_prefix_present = false) (hrep : c.rep_prefix = 0)
    (h64 : c.is_mode64 = true) (b1 b2 b3 : BitVec 8) (h3 : b1.getLsbD 3 = false) (hu : b2.getLsbD 2 = true)
    (hz : b3.getLsbD 7 = false) :
    (Decode_EVEX_Prefix c ⟨8, b1⟩ ⟨8, b2⟩ ⟨8, b3⟩).run σ =
      .ok (((evexCtx0 c b1 b2 b3 σ.cpuidApxF).set_operand_size (evexOsz (evexCtx0 c b1 b2 b3 σ.cpuidApxF)),
        evexMap b1), σ) := by
  have hs3 : Sliceable.slice (⟨8, b1⟩ : Bits) 3 1 = Isa.bv 1 0 := by
    show (⟨1, (b1 >>> 3).setWidth 1⟩ : Bits) = ⟨1, BitVec.ofNat 1 0⟩
    rw [Bits.mk_inj]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using h3
  have hsu : Sliceable.slice (⟨8, b2⟩ : Bits) 2 1 = Isa.bv 1 1 := by
    show (⟨1, (b2 >>> 2).setWidth 1⟩ : Bits) = ⟨1, BitVec.ofNat 1 1⟩
    rw [Bits.mk_inj]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using hu
  have hsz : Sliceable.slice (⟨8, b3⟩ : Bits) 7 1 = Isa.bv 1 0 := by
    show (⟨1, (b3 >>> 7).setWidth 1⟩ : Bits) = ⟨1, BitVec.ofNat 1 0⟩
    rw [Bits.mk_inj]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using hz
  have d01 : decide (Isa.bv 1 0 = Isa.bv 1 1) = false := by decide
  have d10 : decide (Isa.bv 1 1 = Isa.bv 1 0) = false := by decide
  unfold Decode_EVEX_Prefix
  cases hapx : σ.cpuidApxF
  all_goals
    simp only [run_bind, CPUID_APX_F, run_get, run_pure, Outcome.bind, hapx, ite_true, ite_false, Bool.false_eq_true,
      setChainA, setChainB, hs3, hsu, hsz, IsaEq.eq_bits, decide_true, Logic.not_bool, Logic.or_bool, Logic.and_bool,
      h64, hlock, hrex, hosz, hrep, Check_Extended_Prefix_Conflicts, Bool.not_true, Bool.or_false,
      Bool.false_and, Bool.and_false, d01, d10, IsaEq.eq_decide]
    rw [Operand_Size_evex σ h _ rfl rfl, Outcome.bind_ok]
    simp only [ite_pure_pair, run_pure]
    simp only [evexMap, evexCtx0_flat, ite_true, ite_false, Bool.false_eq_true, IsaEq.eq_bits, hs3, hsu, hsz,
      hlock, hrex, hosz, hrep, h64]
    rfl

theorem byte_field (n hi a r k w : Nat) (h : n = 2 ^ k * (2 ^ w * hi + a) + r) (hr : r < 2 ^ k) (ha : a < 2 ^ w) :
    n / 2 ^ k % 2 ^ w = a := by
  subst h
  rw [Nat.mul_comm, Nat.add_comm _ r, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem slice8_field (x : UInt8) (lo w hi a r : Nat) (h : x.toNat = 2 ^ lo * (2 ^ w * hi + a) + r) (hr : r < 2 ^ lo)
    (ha : a < 2 ^ w) : Sliceable.slice (⟨8, x.toBitVec⟩ : Bits) (lo : Int) (w : Int) = Isa.bv w a :=
  slice8_bv x lo w a (byte_field _ hi a r lo w h hr ha)

def ctxE (ds : Segment) (R X B : Nat) (W : Bool) (V L pp : Nat) (apx : Bool) : Instruction_Context :=
  { ctx0 ds with
    evex_prefix_present := true, rex_r3 := Isa.bv 1 (R % 2), rex_x3 := Isa.bv 1 X, rex_b3 := Isa.bv 1 (B % 2),
    rex_r4 := Isa.bv 1 (R / 2), rex_w := Isa.bv 1 W.toNat, vvvv := Isa.bv 4 (V % 16), evex_u := Isa.bv 1 1,
    vex_pp := Isa.bv 2 pp, evex_z := Isa.bv 1 0, evex_LLRC := Isa.bv 2 L, vex_LL := Isa.bv 2 L,
    evex_b := Isa.bv 1 0, evex_v4 := Isa.bv 1 (V / 16), evex_aaa := Isa.bv 3 0,
    evex_dfv := if apx then Isa.bv 4 (15 - V % 16) else Isa.bv 4 0,
    evex_scc := if apx then Isa.bv 4 (8 * (1 - V / 16)) else Isa.bv 4 0,
    operand_size := (if W then 64 else if pp = 1 then 16 else 32), address_size := 64 }

/-- `ctxE` after an address-size prefix `67` if `asz` (32-bit addresses), else `ctxE` (`ctxEA_false`). -/
def ctxEA (ds : Segment) (asz : Bool) (R X B : Nat) (W : Bool) (V L pp : Nat) (apx : Bool) : Instruction_Context :=
  { ctxE ds R X B W V L pp apx with asz_prefix_present := asz, address_size := if asz then 32 else 64 }

theorem ctxEA_false (ds : Segment) (R X B : Nat) (W : Bool) (V L pp : Nat) (apx : Bool) :
    ctxEA ds false R X B W V L pp apx = ctxE ds R X B W V L pp apx := rfl

theorem evexCtx_eq (ds : Segment) (b1 b2 b3 : UInt8) (R X B : Nat) (W : Bool) (V L pp mm : Nat) (apx : Bool)
    (hR : R ≤ 3) (hX : X ≤ 1) (hV : V < 32) (hL : L < 4) (hpp : pp < 4) (hmm : mm < 8)
    (hb1 : b1.toNat = 128 * (1 - R % 2) + 64 * (1 - X) + 32 * (1 - B % 2) + 16 * (1 - R / 2) + mm)
    (hb2 : b2.toNat = 128 * W.toNat + 8 * (15 - V % 16) + 4 + pp)
    (hb3 : b3.toNat = 32 * L + 8 * (1 - V / 16)) (asz : Bool) :
    (evexCtx0 (ctxA ds asz) b1.toBitVec b2.toBitVec b3.toBitVec apx).set_operand_size
      (evexOsz (evexCtx0 (ctxA ds asz) b1.toBitVec b2.toBitVec b3.toBitVec apx)) =
      ctxEA ds asz R X B W V L pp apx := by
  have hw : W.toNat ≤ 1 := Bool.toNat_le W
  have s17 := slice8_field b1 7 1 0 (1 - R % 2) (64 * (1 - X) + 32 * (1 - B % 2) + 16 * (1 - R / 2) + mm)
    (by rw [hb1]; omega) (by omega) (by omega)
  have s16 := slice8_field b1 6 1 (1 - R % 2) (1 - X) (32 * (1 - B % 2) + 16 * (1 - R / 2) + mm)
    (by rw [hb1]; omega) (by omega) (by omega)
  have s15 := slice8_field b1 5 1 (2 * (1 - R % 2) + (1 - X)) (1 - B % 2) (16 * (1 - R / 2) + mm)
    (by rw [hb1]; omega) (by omega) (by omega)
  have s14 := slice8_field b1 4 1 (4 * (1 - R % 2) + 2 * (1 - X) + (1 - B % 2)) (1 - R / 2) mm
    (by rw [hb1]; omega) (by omega) (by omega)
  have s13 := slice8_field b1 3 1 (8 * (1 - R % 2) + 4 * (1 - X) + 2 * (1 - B % 2) + (1 - R / 2)) 0 mm
    (by rw [hb1]; omega) (by omega) (by omega)
  have s27 := slice8_field b2 7 1 0 W.toNat (8 * (15 - V % 16) + 4 + pp) (by rw [hb2]; omega) (by omega) (by omega)
  have s23 := slice8_field b2 3 4 W.toNat (15 - V % 16) (4 + pp) (by rw [hb2]; omega) (by omega) (by omega)
  have s22 := slice8_field b2 2 1 (16 * W.toNat + (15 - V % 16)) 1 pp (by rw [hb2]; omega) (by omega) (by omega)
  have s20 := slice8_field b2 0 2 (32 * W.toNat + 2 * (15 - V % 16) + 1) pp 0 (by rw [hb2]; omega) (by omega)
    (by omega)
  have s37 := slice8_field b3 7 1 0 0 (32 * L + 8 * (1 - V / 16)) (by rw [hb3]; omega) (by omega) (by omega)
  have s35 := slice8_field b3 5 2 0 L (8 * (1 - V / 16)) (by rw [hb3]; omega) (by omega) (by omega)
  have s34 := slice8_field b3 4 1 L 0 (8 * (1 - V / 16)) (by rw [hb3]; omega) (by omega) (by omega)
  have s33 := slice8_field b3 3 1 (2 * L) (1 - V / 16) 0 (by rw [hb3]; omega) (by omega) (by omega)
  have s30 := slice8_field b3 0 3 (4 * L + (1 - V / 16)) 0 0 (by rw [hb3]; omega) (by omega) (by omega)
  have s30' := slice8_field b3 0 4 (2 * L) (8 * (1 - V / 16)) 0 (by rw [hb3]; omega) (by omega) (by omega)
  have s32 := slice8_field b3 2 1 (4 * L + (1 - V / 16)) 0 0 (by rw [hb3]; omega) (by omega) (by omega)
  push_cast at s17 s16 s15 s14 s13 s27 s23 s22 s20 s37 s35 s34 s33 s30 s30' s32
  have n17 : Logic.not (Isa.bv 1 (1 - R % 2)) = Isa.bv 1 (R % 2) := by rw [not_bv 1 _ (by omega)]; congr 1; omega
  have n16 : Logic.not (Isa.bv 1 (1 - X)) = Isa.bv 1 X := by rw [not_bv 1 _ (by omega)]; congr 1; omega
  have n15 : Logic.not (Isa.bv 1 (1 - B % 2)) = Isa.bv 1 (B % 2) := by rw [not_bv 1 _ (by omega)]; congr 1; omega
  have n14 : Logic.not (Isa.bv 1 (1 - R / 2)) = Isa.bv 1 (R / 2) := by rw [not_bv 1 _ (by omega)]; congr 1; omega
  have n23 : Logic.not (Isa.bv 4 (15 - V % 16)) = Isa.bv 4 (V % 16) := by rw [not_bv 4 _ (by omega)]; congr 1; omega
  have n33 : Logic.not (Isa.bv 1 (1 - V / 16)) = Isa.bv 1 (V / 16) := by rw [not_bv 1 _ (by omega)]; congr 1; omega
  have n22 : Logic.not (Isa.bv 1 1) = Isa.bv 1 0 := by decide
  have hp1 : (Isa.bv 2 pp = Isa.bv 2 1) ↔ pp = 1 := by
    rcases (by omega : pp = 0 ∨ pp = 1 ∨ pp = 2 ∨ pp = 3) with rfl | rfl | rfl | rfl <;> decide
  have hw0 : (Isa.bv 1 W.toNat = Isa.bv 1 0) ↔ W = false := by cases W <;> decide
  rw [evexCtx0_flat]
  simp only [evexOsz, s17, s16, s15, s14, s13, s27, s23, s22, s20, s37, s35, s34, s33, s30, s30', s32,
    n17, n16, n15, n14, n23, n33, n22, IsaEq.eq_bits, hp1, hw0, Instruction_Context.set_operand_size]
  cases apx <;> cases W <;> simp only [decide_eq_true_eq, decide_true, ite_true, ite_false, Bool.false_eq_true,
    Bool.true_eq_false, Bool.toNat_true, Bool.toNat_false] <;> rfl


theorem getLsbD_u8 (x : UInt8) (i : Nat) (v : Bool) (h : x.toNat / 2 ^ i % 2 = v.toNat) :
    x.toBitVec.getLsbD i = v := by
  rw [BitVec.getLsbD, UInt8.toNat_toBitVec, Nat.testBit_eq_decide_div_mod_eq, h]
  cases v <;> simp

/-- The EVEX map of an `mmm` field. -/
def evexMapOf : Nat → Instruction_Map
  | 1 => .Map_EVEX_1
  | 2 => .Map_EVEX_2
  | 3 => .Map_EVEX_3
  | _ => .Map_Invalid

theorem evexMap_byte (b1 : UInt8) (hi mm : Nat) (h : b1.toNat = 2 ^ 0 * (2 ^ 3 * hi + mm) + 0) (hmm : 1 ≤ mm ∧ mm ≤ 3) :
    evexMap b1.toBitVec = evexMapOf mm := by
  have s := slice8_field b1 0 3 hi mm 0 h (by decide) (by omega)
  push_cast at s
  simp only [evexMap, s, IsaEq.eq_bits]
  rcases (by omega : mm = 1 ∨ mm = 2 ∨ mm = 3) with rfl | rfl | rfl <;> decide

/-- The prefix decoder on an EVEX prefix as the encoder lays it out (`Fields.evexBytes`), after a
`67` if `asz` (`Fields.aszBytes`). -/
theorem Decode_Prefixes_run_evex (σ : St) (h : Inv σ) (ip : Bits) (f : Fields) (v : EvexFields)
    (hR : f.rexR ≤ 3) (hX : f.rexX + f.rexB / 2 ≤ 1) (hV : v.vvvv < 32) (hL : v.L < 4) (hpp : v.pp < 4)
    (hmm : 1 ≤ v.mmm ∧ v.mmm ≤ 3)
    (hf : ∀ k (hk : k < (f.aszBytes ++ f.evexBytes v).length),
      (Mem_Fetch (ip + (k : Int)) 8).run σ = .ok (⟨8, (f.aszBytes ++ f.evexBytes v)[k].toBitVec⟩, σ)) :
    (Decode_Prefixes ip).run σ =
      .ok ((ctxEA σ.ds f.asz f.rexR (f.rexX + f.rexB / 2) f.rexB f.rexW v.vvvv v.L v.pp σ.cpuidApxF,
        evexMapOf v.mmm, ip + ((f.aszBytes ++ f.evexBytes v).length : Int)), σ) := by
  have hw : f.rexW.toNat ≤ 1 := Bool.toNat_le _
  obtain ⟨hpre, hpost⟩ := fetch_split σ ip _ _ hf
  unfold Fields.evexBytes at hpre hpost ⊢
  have h1 := hpost 1 (by simp)
  have h2 := hpost 2 (by simp)
  have h3 := hpost 3 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2 h3
  rw [show ((1 : Nat) : Int) = 1 from rfl] at h1
  rw [show ((2 : Nat) : Int) = 2 from rfl] at h2
  rw [show ((3 : Nat) : Int) = 3 from rfl] at h3
  generalize hb1 : UInt8.ofNat (128 * (1 - f.rexR % 2) + 64 * (1 - (f.rexX + f.rexB / 2)) + 32 * (1 - f.rexB % 2) +
    16 * (1 - f.rexR / 2) + v.mmm) = b1 at h1
  generalize hb2 : UInt8.ofNat (128 * f.rexW.toNat + 8 * (15 - v.vvvv % 16) + 4 + v.pp) = b2 at h2
  generalize hb3 : UInt8.ofNat (32 * v.L + 8 * (1 - v.vvvv / 16)) = b3 at h3
  have e1 : b1.toNat = 128 * (1 - f.rexR % 2) + 64 * (1 - (f.rexX + f.rexB / 2)) + 32 * (1 - f.rexB % 2) +
      16 * (1 - f.rexR / 2) + v.mmm := by rw [← hb1, UInt8.toNat_ofNat']; omega
  have e2 : b2.toNat = 128 * f.rexW.toNat + 8 * (15 - v.vvvv % 16) + 4 + v.pp := by
    rw [← hb2, UInt8.toNat_ofNat']; omega
  have e3 : b3.toNat = 32 * v.L + 8 * (1 - v.vvvv / 16) := by rw [← hb3, UInt8.toNat_ofNat']; omega
  have hl := Decode_Legacy_Prefixes_run_asz σ h ip f 0x62 (by decide) (by decide) hpre
  have hd := Decode_EVEX_Prefix_run σ h (ctxA σ.ds f.asz) rfl rfl rfl rfl rfl b1.toBitVec b2.toBitVec
    b3.toBitVec (getLsbD_u8 b1 3 false (byte_field _ (8 * (1 - f.rexR % 2) + 4 * (1 - (f.rexX + f.rexB / 2)) +
      2 * (1 - f.rexB % 2) + (1 - f.rexR / 2)) 0 v.mmm 3 1 (by rw [e1]; omega) (by omega) (by omega)))
    (getLsbD_u8 b2 2 true (byte_field _ (16 * f.rexW.toNat + (15 - v.vvvv % 16)) 1 v.pp 2 1 (by rw [e2]; omega)
      (by omega) (by omega)))
    (getLsbD_u8 b3 7 false (byte_field _ 0 0 (32 * v.L + 8 * (1 - v.vvvv / 16)) 7 1 (by rw [e3]; omega) (by omega)
      (by omega)))
  rw [evexCtx_eq σ.ds b1 b2 b3 f.rexR (f.rexX + f.rexB / 2) f.rexB f.rexW v.vvvv v.L v.pp v.mmm σ.cpuidApxF hR hX hV
    hL hpp (by omega) e1 e2 e3, evexMap_byte b1 (16 * (1 - f.rexR % 2) + 8 * (1 - (f.rexX + f.rexB / 2)) +
      4 * (1 - f.rexB % 2) + 2 * (1 - f.rexR / 2)) v.mmm (by rw [e1]; omega) hmm] at hd
  simp only [ctxA] at hd
  simp only [Decode_Prefixes, run_bind, hl, Outcome.bind, Address_Size, ctxP_mode64, ctxP_asz, ite_true,
    run_pure, Fetch_Extended_Prefix_Bytes]
  have e62 : IsaEq.eq (⟨8, UInt8.toBitVec 98⟩ : Bits) (Isa.bv 8 98) = true := by decide
  simp only [e62, h1, h2, h3, Logic.and, Logic.or, ite_true,
    Bool.true_and, Bool.true_or, run_bind, run_pure, Outcome.bind, ctxA_mode64, hd]
  rw [bits_add_add, bits_add_add]
  congr 3
  simp


/-- What `decodeForm` returns for an EVEX encoding `e` with EVEX fields `v` at `pc`, with
`CPUID.APX_F = apx` (`decodeForm_run_evex`): `Enc.decode`, with the context the EVEX prefix gives. -/
def Enc.decodeE (e : Enc) (v : EvexFields) (pc : BitVec 64) (ds : Segment) (apx : Bool) : Decode :=
  { e.decode pc ds with
    context := ctxE ds e.fields.rexR (e.fields.rexX + e.fields.rexB / 2) e.fields.rexB e.fields.rexW v.vvvv v.L v.pp
      apx }

/-- What `decodeForm` returns for an EVEX encoding `e` with EVEX fields `v` at `pc`, with
`CPUID.APX_F = apx`, with or without a `67` (`decodeForm_run_evex`): `Enc.decodeE` with the address size
the prefixes give (`ctxEA`). -/
def Enc.decodeEA (e : Enc) (v : EvexFields) (pc : BitVec 64) (ds : Segment) (apx : Bool) : Decode :=
  { e.decode pc ds with
    context := ctxEA ds e.fields.asz e.fields.rexR (e.fields.rexX + e.fields.rexB / 2) e.fields.rexB e.fields.rexW
      v.vvvv v.L v.pp apx,
    address_size := e.addressSize }

theorem Enc.decodeEA_of_asz (e : Enc) (v : EvexFields) (pc : BitVec 64) (ds : Segment) (apx : Bool)
    (h : e.fields.asz = false) : e.decodeEA v pc ds apx = e.decodeE v pc ds apx := by
  simp only [Enc.decodeEA, Enc.decodeE, Enc.addressSize, h, ctxEA_false]; rfl

/-- An encoder's fields with an EVEX prefix agree with EVEX form `form`'s encoding string and
operand size `os`. -/
structure FitsE (form : FormName) (f : Fields) (v : EvexFields) (os : Int) : Prop where
  evex : f.evex = some v
  r : f.rexR ≤ 3
  x : f.rexX + f.rexB / 2 ≤ 1
  vvvv : v.vvvv < 32
  l : v.L < 4
  pp : v.pp = ppOf form.encoding.mandatoryPrefix
  ppLt : v.pp < 4
  map : 1 ≤ v.mmm ∧ v.mmm ≤ 3 ∧ evexMapOf v.mmm = form.encoding.map
  /-- The form's `L`, `W` and `z` (`z = 0`, which the encoder emits, where the form fixes it). -/
  vform : ∃ vf, form.encoding.vex = some vf ∧ (∀ l, vf.L = some l → v.L = l) ∧
    (∀ w, vf.W = some w → f.rexW = w) ∧ (∀ z, vf.z = some z → z = false)
  opcode : f.opcode = [UInt8.ofNat form.encoding.opcode] ∧ form.encoding.opcode < 256 ∧ form.encoding.plusR = false
  modrmB : ∀ m r rm, f.modrm = some (m, r, rm) → m < 4 ∧ r < 8 ∧ rm < 8
  modrm : match form.encoding.modrm with
    | none => f.modrm = none
    | some none => f.modrm.isSome
    | some (some n) => ∃ m rm, f.modrm = some (m, n, rm)
  mem : ∀ m r rm, f.modrm = some (m, r, rm) → (m = 3 ↔ form.encoding.memory = false)
  size : form.encoding.sizeFor (if f.rexW then 64 else if v.pp = 1 then 16 else 32) = os

theorem evexBytes_length (f : Fields) (v : EvexFields) : (f.evexBytes v).length = 4 := rfl

/-- `decodeForm` on the encoder's bytes for an EVEX encoding: a `67` if `asz`, the EVEX prefix, the opcode byte and
the ModRM byte. -/
theorem decodeForm_run_evex (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (v : EvexFields) (hfits : FitsE e.form e.fields v e.operandSize)
    (rest : List UInt8)
    (hbytes : e.bytes = e.fields.aszBytes ++ e.fields.evexBytes v ++ e.fields.opcode ++ e.fields.modrmBytes ++ rest)
    (hip : e.ipOffset = (e.fields.aszBytes ++ e.fields.evexBytes v ++ e.fields.opcode ++ e.fields.modrmBytes).length) :
    (decodeForm e.form).run σ = .ok (e.decodeEA v p.lower.toBitVec σ.ds σ.cpuidApxF, σ) := by
  obtain ⟨hop, h256, hplus⟩ := hfits.opcode
  obtain ⟨vf, hvf, hL, hW, hz⟩ := hfits.vform
  obtain ⟨hm1, hm3, hmap⟩ := hfits.map
  have hvl := evexBytes_length e.fields v
  have hal : e.fields.aszBytes.length ≤ 1 := by unfold Fields.aszBytes; split <;> simp
  have hml : e.fields.modrmBytes.length ≤ 1 := by
    cases hm : e.fields.modrm <;> simp [Fields.modrmBytes, hm]
  have hfk : ∀ k (hk : k < (e.fields.aszBytes ++ e.fields.evexBytes v ++ e.fields.opcode ++ e.fields.modrmBytes).length),
      (Mem_Fetch ((⟨64, p.lower.toBitVec⟩ : Bits) + (k : Int)) 8).run σ =
        .ok (⟨8, (e.fields.aszBytes ++ e.fields.evexBytes v ++ e.fields.opcode ++ e.fields.modrmBytes)[k].toBitVec⟩, σ) := by
    intro k hk
    have hk' : k < e.bytes.length := by rw [hbytes]; simp only [List.length_append] at hk ⊢; omega
    rw [fetch_byte e p σ h hp hrip k hk' (by simp only [List.length_append, hop, List.length_singleton] at hk; omega)]
    congr 3
    simp only [hbytes]
    rw [List.getElem_append_left (by simp at hk ⊢; omega)]
  have hdp := Decode_Prefixes_run_evex σ h ⟨64, p.lower.toBitVec⟩ e.fields v hfits.r hfits.x hfits.vvvv
    hfits.l hfits.ppLt ⟨hm1, hm3⟩ (fun k hk => by
      rw [hfk k (by simp at hk ⊢; omega)]
      congr 3
      simp only [List.append_assoc (e.fields.aszBytes ++ e.fields.evexBytes v) e.fields.opcode e.fields.modrmBytes,
        List.getElem_append_left hk])
  have hpp : ((Isa.bv 2 v.pp).v.toNat == ppOf e.form.encoding.mandatoryPrefix) = true := by
    have := hfits.ppLt; rw [← hfits.pp]; simp [Isa.bv, Nat.mod_eq_of_lt (show v.pp < 2 ^ 2 by omega)]
  simp only [decodeForm, run_bind, RIP, run_get, run_pure, Outcome.bind, hrip, hdp, hmap, beq_self_eq_true,
    ite_true, hvf]
  generalize hc : ctxEA σ.ds e.fields.asz e.fields.rexR (e.fields.rexX + e.fields.rexB / 2) e.fields.rexB e.fields.rexW v.vvvv v.L
    v.pp σ.cpuidApxF = c
  have hc1 : c.evex_prefix_present = true := by rw [← hc]; rfl
  have hc2 : c.vex_pp = Isa.bv 2 v.pp := by rw [← hc]; rfl
  have hc3 : c.vex_LL.v.toNat = v.L := by
    rw [← hc]; have := hfits.l; simp [ctxEA, ctxE, Isa.bv, Nat.mod_eq_of_lt (show v.L < 2 ^ 2 by omega)]
  have hc4 : c.rex_w.v.toNat = e.fields.rexW.toNat := by rw [← hc]; cases e.fields.rexW <;> rfl
  have hc6 : e.form.encoding.operandSize.getD (if e.form.encoding.default64 && c.operand_size == 32 then 64
      else c.operand_size) = e.operandSize := by rw [← hc]; exact hfits.size
  have hc7 : c.evex_z.v.toNat = 0 := by rw [← hc]; rfl
  simp only [hc1, Bool.or_true, ite_true]
  have hrest : (decodeOpcode e.form.encoding c ⟨64, p.lower.toBitVec + BitVec.ofNat 64 (e.fields.aszBytes ++ e.fields.evexBytes v).length⟩).run σ
      = .ok (e.decodeEA v p.lower.toBitVec σ.ds σ.cpuidApxF, σ) := by
    have hlen := hfk (e.fields.aszBytes ++ e.fields.evexBytes v).length (by simp [hop])
    have hfo : (Mem_Fetch (⟨64, p.lower.toBitVec + BitVec.ofNat 64 (e.fields.aszBytes ++ e.fields.evexBytes v).length⟩ : Bits) 8).run σ =
        .ok (⟨8, (UInt8.ofNat e.form.encoding.opcode).toBitVec⟩, σ) := by
      rw [← bits64_add, hlen]; simp [hop, List.getElem_append_right]
    have hfm : ∀ m r rm, e.fields.modrm = some (m, r, rm) →
        (Mem_Fetch (⟨64, p.lower.toBitVec + BitVec.ofNat 64 ((e.fields.aszBytes ++ e.fields.evexBytes v).length + 1)⟩ : Bits) 8).run σ =
          .ok (⟨8, (modrmByte m r rm).toBitVec⟩, σ) := by
      intro m r rm hmr
      have hmb : e.fields.modrmBytes = [modrmByte m r rm] := by simp [Fields.modrmBytes, hmr, modrmByte]
      rw [← bits64_add, hfk _ (by simp [hop, hmb]; omega)]
      have hidx : e.fields.aszBytes ++ e.fields.evexBytes v ++ e.fields.opcode ++ e.fields.modrmBytes =
          (e.fields.aszBytes ++ e.fields.evexBytes v) ++ [UInt8.ofNat e.form.encoding.opcode, modrmByte m r rm] := by
        simp [hop, hmb]
      simp only [hidx]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [decodeOpcode_run_ctx e e.form.encoding c p.lower.toBitVec σ _ e.form.encoding.opcode h256 hplus rfl
      (by simp [hop]) hc6 hfits.modrmB hfits.modrm hfits.mem hfo (by rw [hip, hop]; simp; omega) hfm, ← hc]
    rfl
  have hpp' : (c.vex_pp.v.toNat == ppOf e.form.encoding.mandatoryPrefix) = true := by rw [hc2]; exact hpp
  have hL' : ∀ l, vf.L = some l → (c.vex_LL.v.toNat == l) = true := fun l hl => by simp [hc3, hL l hl]
  have hW' : ∀ w, vf.W = some w → (c.rex_w.v.toNat == w.toNat) = true := fun w hw => by simp [hc4, hW w hw]
  have hz' : ∀ z, vf.z = some z → (c.evex_z.v.toNat == z.toNat) = true := fun z hz0 => by simp [hc7, hz z hz0]
  rw [bits64_add]
  cases hl : vf.L <;> cases hw : vf.W <;> cases hzz : vf.z <;>
    simp only [hpp', hL', hW', hz', hl, hw, hzz, ite_true] <;> exact hrest


/-! ## The encoder's EVEX rows -/

/-- The REX-like fields of an EVEX encoding's operands, for a row with a memory operand (`mem`) or
without: `R R'` and `B X` hold the high bits of register numbers up to 31, except that with a memory
operand `B` and `X` are a base's and an index's (`P0` then has `X` from the index and no `X` from
`B`). -/
structure Fields.GoodE (mem : Bool) (f : Fields) : Prop where
  r : f.rexR ≤ 3
  b : f.rexB ≤ 3
  x : f.rexX ≤ 1
  noMem : mem = false → f.rexX = 0
  isMem : mem = true → f.rexB ≤ 1
  modrmB : ∀ m r rm, f.modrm = some (m, r, rm) → m < 4 ∧ r < 8 ∧ rm < 8

theorem Fields.GoodE.xb {mem : Bool} {f : Fields} (h : f.GoodE mem) : f.rexX + f.rexB / 2 ≤ 1 := by
  have := h.r; have := h.b; have := h.x
  cases mem
  · have := h.noMem rfl; omega
  · have := h.isMem rfl; omega

/-- What an EVEX row's operands may be: registers up to 31 (up to 15 in `r/m` next to a memory
operand), a memory operand only if `mem`, and no `+r` register. -/
def Place.okE (mem : Bool) : Place → Prop
  | .reg n _ _ => n < 32
  | .rmReg n _ _ => n < (if mem then 16 else 32)
  | .opReg n _ _ => n < 16
  | .digit n => n < 8
  | .rmBytes mod rm _ => mod < 3 ∧ rm < 8
  | .rmMem _ | .rmMemN .. => mem = true
  | .imm _ => True

theorem Place.apply_goodE (val : Val) (wide : Bool) (mem : Bool) (p : Place) (f f' : Fields) (hp : p.okE mem)
    (hf : f.GoodE mem) (h : p.apply val wide f = some f') :
    f'.GoodE mem ∧ f'.opcode = p.opcode f.opcode ∧ f'.osz = f.osz ∧ f'.rexW = f.rexW ∧
      (∀ s, ModrmAbs s f.modrm → ModrmAbs (p.shape s) f'.modrm) ∧
      ∀ k, KindAbs k f.modrm → KindAbs (p.kind k) f'.modrm := by
  have hg := hf.modrmB (f.modrm.getD (0, 0, 0)).1 (f.modrm.getD (0, 0, 0)).2.1 (f.modrm.getD (0, 0, 0)).2.2
  have hg' : f.modrm.isSome → _ := fun hs => hg (by cases hm : f.modrm <;> simp_all)
  obtain ⟨hr, hb, hx, hnm, him, hmB⟩ := hf
  cases p with
  | reg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    simp only [Place.okE] at hp
    refine ⟨⟨by simp; omega, hb, hx, hnm, him, ?_⟩, rfl, rfl, rfl, fun s _ => by simp [Place.shape, ModrmAbs], ?_⟩
    · intro m r rm hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
      cases hmo : f.modrm <;> simp_all <;> omega
    · intro k hk b hb'
      obtain ⟨mo, r, rm, hm, hiff⟩ := hk b hb'
      exact ⟨mo, n % 8, rm, by simp [hm], hiff⟩
  | rmReg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    simp only [Place.okE] at hp
    refine ⟨⟨hr, ?_, hx, hnm, ?_, ?_⟩, rfl, rfl, rfl, fun s hs => ModrmAbs.getD s _ hs _ _, ?_⟩
    · cases mem <;> simp at hp ⊢ <;> omega
    · intro hm; subst hm; simp at hp ⊢; omega
    · intro m r rm hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
      cases hmo : f.modrm <;> simp_all <;> omega
    · intro k _ b hb'
      simp only [Place.kind, Option.some.injEq] at hb'; subst hb'
      exact ⟨3, _, _, rfl, by simp⟩
  | rmMem a =>
    simp only [Place.apply] at h
    simp only [Place.okE] at hp; subst hp
    cases hmf : memFields val wide a with
    | none => simp [hmf] at h
    | some v =>
      obtain ⟨mod, rm, b, x, tail⟩ := v
      obtain ⟨h1, h2, h3, h4⟩ := memFields_bounds val wide a mod rm b x tail hmf
      simp only [hmf] at h
      have h : _ = f' := Option.some.inj h; subst h
      refine ⟨⟨hr, by simp; omega, h4, nofun, fun _ => h3, ?_⟩, rfl, rfl, rfl, fun s hs => ModrmAbs.getD s _ hs _ _, ?_⟩
      · intro m r rm' hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
        cases hmo : f.modrm <;> simp_all <;> omega
      · intro k _ b hb'
        simp only [Place.kind, Option.some.injEq] at hb'; subst hb'
        exact ⟨mod, _, _, rfl, by simp; omega⟩
  | rmMemN a n =>
    simp only [Place.apply] at h
    simp only [Place.okE] at hp; subst hp
    cases hmf : memFieldsN val wide n a with
    | none => simp [hmf] at h
    | some v =>
      obtain ⟨mod, rm, b, x, tail⟩ := v
      obtain ⟨mod', t', hmf', hmod, -⟩ := memFieldsN_some val wide n a mod rm b x tail hmf
      obtain ⟨-, h2, h3, h4⟩ := memFields_bounds val wide a mod' rm b x t' hmf'
      simp only [hmf] at h
      have h : _ = f' := Option.some.inj h; subst h
      refine ⟨⟨hr, by simp; omega, h4, nofun, fun _ => h3, ?_⟩, rfl, rfl, rfl, fun s hs => ModrmAbs.getD s _ hs _ _, ?_⟩
      · intro m r rm' hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
        cases hmo : f.modrm <;> simp_all <;> omega
      · intro k _ b hb'
        simp only [Place.kind, Option.some.injEq] at hb'; subst hb'
        exact ⟨mod, _, _, rfl, by simp; omega⟩
  | opReg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    simp only [Place.okE] at hp
    exact ⟨⟨hr, by simp; omega, hx, hnm, fun _ => by simp; omega, hmB⟩, rfl, rfl, rfl, fun s hs => hs, fun k hk => hk⟩
  | digit n =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    simp only [Place.okE] at hp
    refine ⟨⟨hr, hb, hx, hnm, him, ?_⟩, rfl, rfl, rfl, fun s _ => ⟨_, _, rfl⟩, ?_⟩
    · intro m r rm hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
      cases hmo : f.modrm <;> simp_all <;> omega
    · intro k hk b hb'
      obtain ⟨mo, r, rm, hm, hiff⟩ := hk b hb'
      exact ⟨mo, n, rm, by simp [hm], hiff⟩
  | imm bs =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    exact ⟨⟨hr, hb, hx, hnm, him, hmB⟩, rfl, rfl, rfl, fun s hs => hs, fun k hk => hk⟩
  | rmBytes mod rm tail =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    simp only [Place.okE] at hp
    refine ⟨⟨hr, hb, hx, hnm, him, ?_⟩, rfl, rfl, rfl, fun s hs => ModrmAbs.getD s _ hs _ _, ?_⟩
    · intro m r rm' hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
      cases hmo : f.modrm <;> simp_all <;> omega
    · intro k _ b hb'
      simp only [Place.kind, Option.some.injEq] at hb'; subst hb'
      exact ⟨mod, _, _, rfl, by simp; omega⟩

theorem foldlM_goodE (val : Val) (wide : Bool) (mem : Bool) :
    ∀ (ps : List Place) (f f' : Fields) (s : Option (Option Nat)) (k : Option Bool), (∀ p ∈ ps, p.okE mem) →
      f.GoodE mem → ModrmAbs s f.modrm → KindAbs k f.modrm → ps.foldlM (Place.apply val wide) f = some f' →
      f'.GoodE mem ∧ f'.opcode = ps.foldl Place.opcode f.opcode ∧ f'.osz = f.osz ∧ f'.rexW = f.rexW ∧
        ModrmAbs (ps.foldl Place.shape s) f'.modrm ∧ KindAbs (ps.foldl Place.kind k) f'.modrm
  | [], f, f', s, k, _, hf, hs, hk, h => by
    simp only [List.foldlM_nil] at h; cases h; exact ⟨hf, rfl, rfl, rfl, hs, hk⟩
  | p :: ps, f, f', s, k, hok, hf, hs, hk, h => by
    simp only [List.foldlM_cons] at h
    cases hp : p.apply val wide f with
    | none => simp [hp] at h
    | some g =>
      simp only [hp] at h
      obtain ⟨hg, ho, hz, hw, hm, hkd⟩ := Place.apply_goodE val wide mem p f g (hok p (by simp)) hf hp
      obtain ⟨hg', ho', hz', hw', hm', hk'⟩ :=
        foldlM_goodE val wide mem ps g f' (p.shape s) (p.kind k) (fun q hq => hok q (by simp [hq])) hg (hm s hs)
          (hkd k hk) h
      refine ⟨hg', ?_, hz'.trans hz, hw'.trans hw, hm', hk'⟩
      rw [ho', ho]; rfl

/-- What `evexRow` needs of a form's encoding string: an EVEX form (with `z` unfixed or 0) in map
`0F`, `0F 38` or `0F 3A`, a 128-, 256- or 512-bit (or `LIG`) vector length, a single opcode byte
without `+r`, and a `66`, `F2` or `F3` mandatory prefix or none. -/
def FormEncoding.evexOk (enc : FormEncoding) : Bool :=
  match enc.vex with
  | some vf => (vf.z == none || vf.z == some false) &&
      (vf.L == none || vf.L == some 0 || vf.L == some 1 || vf.L == some 2) && 1 ≤ evexMmm enc.map &&
      evexMmm enc.map ≤ 3 && evexMapOf (evexMmm enc.map) == enc.map && enc.opcode < 256 && !enc.plusR &&
      ppOf enc.mandatoryPrefix < 4
  | none => false

/-- The EVEX fields `evexRow form vvvv` emits. -/
def evexFieldsOf (form : FormName) (vvvv : Nat) : EvexFields :=
  { mmm := evexMmm form.encoding.map, L := ((form.encoding.vex.getD { L := none, W := none, z := none }).L.getD 0),
    pp := ppOf form.encoding.mandatoryPrefix, vvvv }

/-- An `evexRow`'s encodings, with a `67` if `a`, fit its form, laid out as `decodeForm_run_evex` needs. -/
theorem evexRow_fits (val : Val) (wide : Bool) (form : FormName) (vvvv : Nat) (ps : List Place) (a : Bool) (e : Enc)
    (mem : Bool) (h : ((evexRow form vvvv ps).withAsz a).encode val wide = some e) (hok : form.encoding.evexOk = true)
    (hvv : vvvv < 32) (hps : ∀ p ∈ ps, p.okE mem) (hpr : ps.any Place.isOpReg = false)
    (hm : Covers form.encoding.modrm ((form.digits ++ ps).foldl Place.shape none))
    (hk : form.encoding.modrm.isSome → ps.foldl Place.kind none = some form.encoding.memory) :
    ∃ rest, FitsE e.form e.fields (evexFieldsOf form vvvv) e.operandSize ∧
      e.bytes = e.fields.aszBytes ++ e.fields.evexBytes (evexFieldsOf form vvvv) ++ e.fields.opcode ++
        e.fields.modrmBytes ++ rest ∧
      e.ipOffset = (e.fields.aszBytes ++ e.fields.evexBytes (evexFieldsOf form vvvv) ++ e.fields.opcode ++
        e.fields.modrmBytes).length ∧ e.fields.asz = a := by
  obtain ⟨vf, hvf⟩ : ∃ vf, form.encoding.vex = some vf := by
    cases hv : form.encoding.vex with
    | none => simp [FormEncoding.evexOk, hv] at hok
    | some vf => exact ⟨vf, rfl⟩
  simp only [FormEncoding.evexOk, hvf, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hz, hL⟩, hm1⟩, hm3⟩, hmap⟩, h256⟩, hplus⟩, hpp⟩ := hok
  have hdig : ∀ p ∈ form.digits, p.okE mem := by
    have hv := FormName.valid form
    intro p hp
    simp only [FormName.digits] at hp
    split at hp
    · rename_i n hn
      simp only [List.mem_singleton] at hp; subst hp
      simp only [FormEncoding.valid, hn] at hv
      show n < 8
      cases hesc : escOf form.encoding.map <;> simp only [hesc, Bool.and_eq_true, decide_eq_true_eq] at hv <;>
        exact hv.2
    · exact absurd hp List.not_mem_nil
  simp only [Row.encode] at h
  obtain ⟨f, hf, hfin⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rex, hrex, hform, hfld, hos, hb, hip⟩ := finish_layout f _ _ e hfin
  have hfe : f.evex = some (evexFieldsOf form vvvv) := foldlM_evex val wide _ _ f hf
  obtain ⟨-, hpa, -, hpv⟩ := foldlM_pre val wide _ _ f hf
  have hpre : f.prefix rex = f.aszBytes ++ f.evexBytes (evexFieldsOf form vvvv) :=
    Fields.prefix_evex f rex _ hpv hfe
  obtain ⟨hg, ho, -, hw, hmo, hkd⟩ :=
    foldlM_goodE val wide mem ((evexRow form vvvv ps).withAsz a).places ((evexRow form vvvv ps).withAsz a).base f
      none none
      (fun p hp => by
        simp only [evexRow, Row.withAsz, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hdig p hp
        · exact hps p hp)
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ => rfl, fun _ => Nat.zero_le _, fun _ _ _ h => nomatch h⟩
      rfl (by simp [KindAbs, evexRow, Row.withAsz]) hf
  have h' : ModrmAbs form.encoding.modrm f.modrm := ModrmAbs.of_covers _ _ _ hm hmo
  have hop : f.opcode = [UInt8.ofNat form.encoding.opcode] := by
    rw [ho]; simp only [evexRow, Row.withAsz]
    exact opcode_fold_none _ _ (by rw [FormName.isOpReg_digits]; exact hpr)
  rw [hform, hfld, hos, show ((evexRow form vvvv ps).withAsz a).form = form from rfl]
  refine ⟨f.tail ++ f.imm, ⟨hfe, hg.r, hg.xb, hvv, ?_, rfl, hpp, ⟨hm1, hm3, hmap⟩,
    ⟨vf, hvf, ?_, ?_, ?_⟩, ⟨hop, h256, hplus⟩, hg.modrmB, ?_, ?_, ?_⟩, by rw [hb, hpre], by rw [hip, hpre], hpa⟩
  · simp only [evexFieldsOf, hvf, Option.getD_some]; rcases hL with ((hl | hl) | hl) | hl <;> simp [hl]
  · intro l hl; simp [evexFieldsOf, hvf, hl]
  · intro w hw'; rw [hw]; simp [evexRow, Row.withAsz, hvf, hw']
  · intro z hz'; rcases hz with hz | hz <;> rw [hz] at hz' <;> cases hz'; rfl
  · revert h'; cases form.encoding.modrm with
    | none => exact id
    | some x => cases x <;> exact id
  · intro m rg rm hmr
    have hsome : form.encoding.modrm.isSome := by
      revert h'; cases form.encoding.modrm with
      | none => intro h'; simp [ModrmAbs, hmr] at h'
      | some x => intro _; rfl
    obtain ⟨mo, r', rm', hm', hiff⟩ := hkd _ (by simp only [evexRow, Row.withAsz, FormName.kind_digits]; exact hk hsome)
    rw [hmr] at hm'; cases hm'; exact hiff
  · rw [hw]; rfl


/-- The EVEX fields of an encoding (default ones for another encoding, where they are not used). -/
def Enc.evexF (e : Enc) : EvexFields := e.fields.evex.getD { mmm := 0, L := 0, pp := 0, vvvv := 0 }

/-- An encoding laid out as `decodeForm_run_evex` needs: an EVEX encoding that fits its form, with a
`67` if `asz` (32-bit addresses). -/
def EvexLayoutA (e : Enc) : Prop :=
  ∃ rest, FitsE e.form e.fields e.evexF e.operandSize ∧
    e.bytes = e.fields.aszBytes ++ e.fields.evexBytes e.evexF ++ e.fields.opcode ++ e.fields.modrmBytes ++ rest ∧
    e.ipOffset = (e.fields.aszBytes ++ e.fields.evexBytes e.evexF ++ e.fields.opcode ++ e.fields.modrmBytes).length

/-- `EvexLayoutA` without a `67` (64-bit addresses). -/
def EvexLayout (e : Enc) : Prop :=
  ∃ rest, FitsE e.form e.fields e.evexF e.operandSize ∧
    e.bytes = e.fields.aszBytes ++ e.fields.evexBytes e.evexF ++ e.fields.opcode ++ e.fields.modrmBytes ++ rest ∧
    e.ipOffset = (e.fields.aszBytes ++ e.fields.evexBytes e.evexF ++ e.fields.opcode ++ e.fields.modrmBytes).length ∧
    e.fields.asz = false

theorem EvexLayout.toA {e : Enc} (h : EvexLayout e) : EvexLayoutA e :=
  let ⟨rest, h1, h2, h3, _⟩ := h; ⟨rest, h1, h2, h3⟩

/-- An `evexRow`'s encodings with a `67` if `a` are laid out as `decodeForm_run_evex` needs. -/
theorem evexRow_layoutA (val : Val) (wide : Bool) (form : FormName) (vvvv : Nat) (ps : List Place) (a : Bool)
    (e : Enc) (mem : Bool) (h : ((evexRow form vvvv ps).withAsz a).encode val wide = some e)
    (hok : form.encoding.evexOk = true) (hvv : vvvv < 32) (hps : ∀ p ∈ ps, p.okE mem)
    (hpr : ps.any Place.isOpReg = false)
    (hm : Covers form.encoding.modrm ((form.digits ++ ps).foldl Place.shape none))
    (hk : form.encoding.modrm.isSome → ps.foldl Place.kind none = some form.encoding.memory) :
    EvexLayoutA e ∧ e.fields.asz = a := by
  obtain ⟨rest, hf, hb, hi, ha⟩ := evexRow_fits val wide form vvvv ps a e mem h hok hvv hps hpr hm hk
  have hv : e.evexF = evexFieldsOf form vvvv := by simp [Enc.evexF, hf.evex]
  exact ⟨⟨rest, hv ▸ hf, hv ▸ hb, hv ▸ hi⟩, ha⟩

/-- An `evexRow`'s encodings are laid out as `decodeForm_run_evex` needs. -/
theorem evexRow_layout (val : Val) (wide : Bool) (form : FormName) (vvvv : Nat) (ps : List Place) (e : Enc)
    (mem : Bool) (h : (evexRow form vvvv ps).encode val wide = some e) (hok : form.encoding.evexOk = true)
    (hvv : vvvv < 32) (hps : ∀ p ∈ ps, p.okE mem) (hpr : ps.any Place.isOpReg = false)
    (hm : Covers form.encoding.modrm ((form.digits ++ ps).foldl Place.shape none))
    (hk : form.encoding.modrm.isSome → ps.foldl Place.kind none = some form.encoding.memory) : EvexLayout e := by
  obtain ⟨⟨rest, hf, hb, hi⟩, ha⟩ := evexRow_layoutA val wide form vvvv ps false e mem h hok hvv hps hpr hm hk
  exact ⟨rest, hf, hb, hi, ha⟩

/-- The spec's step with the decoder's outputs given by an EVEX encoding `e`'s fields, with or without
a `67`. -/
def Sdm.runAtEA (e : Enc) (pc : BitVec 64) (σ : St) : Outcome (Unit × St) :=
  (step (e.form.run (e.decodeEA e.evexF pc σ.ds σ.cpuidApxF))).run σ

/-- The spec's step with the decoder's outputs given by an EVEX encoding `e`'s fields, without a `67`. -/
def Sdm.runAtE (e : Enc) (pc : BitVec 64) (σ : St) : Outcome (Unit × St) :=
  (step (e.form.run (e.decodeE e.evexF pc σ.ds σ.cpuidApxF))).run σ

/-- What the effective-address lemmas need of the context of an EVEX encoding, with or without a
`67`, whose memory operand's registers are among the first 16 (`rexB ≤ 1`). -/
theorem MemCtx.ofEncEA (e : Enc) (v : EvexFields) (pc : BitVec 64) (ds : Segment) (apx : Bool)
    (hB : e.fields.rexB ≤ 1) : MemCtx (e.decodeEA v pc ds apx).context e.fields.rexB e.fields.rexX := by
  have h2 : e.fields.rexB / 2 = 0 := by omega
  have h1 : e.fields.rexB % 2 = e.fields.rexB := by omega
  exact ⟨rfl, by simp only [Enc.decodeEA, ctxEA, ctxE, h1], rfl,
    by simp only [Enc.decodeEA, ctxEA, ctxE, h2, Nat.add_zero], rfl, rfl⟩

theorem Sdm.runAtEA_of_asz (e : Enc) (pc : BitVec 64) (σ : St) (h : e.fields.asz = false) :
    Sdm.runAtEA e pc σ = Sdm.runAtE e pc σ := by
  simp only [Sdm.runAtEA, Sdm.runAtE, Enc.decodeEA_of_asz _ _ _ _ _ h]

/-- For an EVEX encoding, with or without a `67`, the spec's step is the form run on the encoder's
fields. -/
theorem Sdm.run_eq_evexA (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (hl : EvexLayoutA e) : Sdm.run e σ = Sdm.runAtEA e p.lower.toBitVec σ := by
  obtain ⟨rest, hfits, hbytes, hip⟩ := hl
  have hd := decodeForm_run_evex e p (resetStep σ) (Inv_resetStep σ h) ⟨hp.1, hp.2, hp.3⟩ hrip e.evexF hfits rest
    hbytes hip
  simp only [Sdm.run, Sdm.runAtEA, step, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hd]
  rfl

/-- For an EVEX encoding, the spec's step is the form run on the encoder's fields. -/
theorem Sdm.run_eq_evex (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (hl : EvexLayout e) : Sdm.run e σ = Sdm.runAtE e p.lower.toBitVec σ := by
  obtain ⟨rest, h1, h2, h3, h4⟩ := hl
  rw [Sdm.run_eq_evexA e p σ h hp hrip ⟨rest, h1, h2, h3⟩, Sdm.runAtEA_of_asz _ _ _ h4]


/-! ## Glue for EVEX instructions

`DetStep` and `FaultStep` with the spec's step on an EVEX encoding's fields (`Sdm.runAtE`), and the
`matches_of_*With` lemmas for them: every encoding of the instruction is laid out as
`decodeForm_run_evex` needs (`EvexLayout`). -/

structure DetStepE [Labels] (i : Instr) (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  intro ::
  run : ∃ (u : Bool) (σ' : Bool → St) (k : Bool → MachineState),
    (Sdm.runAtE e p.lower.toBitVec σ).Picks u (fun a => ((), σ' a)) ∧
    (∀ a, Inv (σ' a) ∧ (σ' a).fixed = σ.fixed ∧ Rel (k a) (σ' a)) ∧
    ∀ post, (Kraken.run i s p).All post ↔ Pick.all u (fun a => post (k a))

structure FaultStepE [Labels] (i : Instr) (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  intro ::
  run : ∃ (Q : Prop) (u : Bool) (σ' : Bool → St) (k : Bool → MachineState),
    (∀ post, (Kraken.run i s p).All post ↔ Q ∧ Pick.all u (fun a => post (k a))) ∧
    (¬ Q → ∀ P, ¬ (Sdm.runAtE e p.lower.toBitVec σ).All P) ∧
    (Q → (Sdm.runAtE e p.lower.toBitVec σ).Picks u (fun a => ((), σ' a)) ∧
      ∀ a, Inv (σ' a) ∧ (σ' a).fixed = σ.fixed ∧ Rel (k a) (σ' a))

/-- `matches_of_stepWith` for an EVEX instruction. -/
theorem matches_of_stepEvex (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (hl : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      EvexLayout e)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → DetStepE i e s p σ) : MatchesSDM i := by
  refine MatchesSDM.ofBaseWith P hP (fun p choice e he s σ post hs hPσ hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hPσ hspec => ?_)
  · obtain ⟨u, σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs hPσ).run
    rw [Sdm.run_eq_evex e p σ hs.inv hs.placed hs.rel.pc (hl p choice e he), hrun]
    exact ((hK post).mp hk).imp fun a hk => ⟨(hr a).1, (hr a).2.1, k a, (hr a).2.2, hk⟩
  · obtain ⟨u, σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs hPσ).run
    rw [Sdm.run_eq_evex e p σ hs.inv hs.placed hs.rel.pc (hl p choice e he), hrun] at hspec
    exact (hK post).mpr (hspec.imp fun a h => h (k a) (hr a).2.2)

/-- `matches_of_faultWith` for an EVEX instruction. -/
theorem matches_of_faultEvex (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (hl : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      EvexLayout e)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → FaultStepE i e s p σ) : MatchesSDM i := by
  refine MatchesSDM.ofBaseWith P hP (fun p choice e he s σ post hs hPσ hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hPσ hspec => ?_)
  · obtain ⟨Q, u, σ', k, hK, _, ht⟩ := (h p choice e he s σ hs hPσ).run
    rw [Sdm.run_eq_evex e p σ hs.inv hs.placed hs.rel.pc (hl p choice e he)]
    obtain ⟨hQ, hk⟩ := (hK post).mp hk
    obtain ⟨hrun, hr⟩ := ht hQ
    exact (hrun _).mpr (hk.imp fun a hk => ⟨(hr a).1, (hr a).2.1, k a, (hr a).2.2, hk⟩)
  · obtain ⟨Q, u, σ', k, hK, hf, ht⟩ := (h p choice e he s σ hs hPσ).run
    rw [Sdm.run_eq_evex e p σ hs.inv hs.placed hs.rel.pc (hl p choice e he)] at hspec
    by_cases hQ : Q
    · obtain ⟨hrun, hr⟩ := ht hQ
      exact (hK post).mpr ⟨hQ, ((hrun _).mp hspec).imp fun a h => h (k a) (hr a).2.2⟩
    · exact absurd hspec (hf hQ _)

/-! ## Glue for EVEX instructions of either address size

As for VEX (`matches_of_stepVexA`): the spec's step on an EVEX encoding's fields with or without a
`67` (`Sdm.runAtEA`), every encoding laid out as `decodeForm_run_evex` needs (`EvexLayoutA`). -/

abbrev DetStepEA [Labels] := DetStepG Sdm.runAtEA

abbrev FaultStepEA [Labels] := FaultStepG Sdm.runAtEA

abbrev MemStepEA [Labels] := MemStepG Sdm.runAtEA

theorem runsAs_evexA (i : Instr)
    (hl : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      EvexLayoutA e) : ∀ [Labels], RunsAs Sdm.runAtEA i :=
  fun p choice e he σ hσ hp hrip => Sdm.run_eq_evexA e p σ hσ hp hrip (hl p choice e he)

/-- `matches_of_stepWithG` for an EVEX instruction of either address size. -/
theorem matches_of_stepEvexA (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (hl : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      EvexLayoutA e)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → DetStepEA i e s p σ) : MatchesSDM i :=
  matches_of_stepWithG Sdm.runAtEA i P hP h (runsAs_evexA i hl)

/-- `matches_of_faultWithG` for an EVEX instruction of either address size. -/
theorem matches_of_faultEvexA (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (hl : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      EvexLayoutA e)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → FaultStepEA i e s p σ) : MatchesSDM i :=
  matches_of_faultWithG Sdm.runAtEA i P hP h (runsAs_evexA i hl)

/-- `matches_of_memWithG` for an EVEX instruction of either address size. -/
theorem matches_of_memEvexA (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (hl : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      EvexLayoutA e)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → MemStepEA i e s p σ) : MatchesSDM i :=
  matches_of_memWithG Sdm.runAtEA i P hP h (runsAs_evexA i hl)

end KrakenSDM.Spec
