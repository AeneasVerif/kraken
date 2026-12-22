/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloatStdlib
public import Kraken.Float.RNEPortaFloat
import Kraken.Float.RNEPortaFloatLattice
import RNEPortaFloatHardwareSound
import ArchFloatHardwareEquiv.RV64GC
import IEEEFloat.Core.Ops
import IEEEFloat.Core.Compare
import IEEEFloat.Core.ToInt

/-!
# RNEPortaFloatStdlibEquiv: Exact Bidirectional Equivalence with `RNEPortaFloat`

Proves exact bidirectional equivalence (`=` on pure functions, `↔` on every `WP` and `Option`
operation) between `RNEPortaFloatStdlib` (built solely on Lean `Init.Data.Float.Model`) and
`RNEPortaFloat` + `NondetFloatCore`, via `IEEEFloat.Core` and `RNEPortaFloatLattice`.
-/

namespace RNEPortaFloatStdlibEquiv

@[expose] public section
open Float.Model

/-- Convert `RNEPortaFloatStdlib.Bits f` to `NondetFloatCore.Bits f`. -/
abbrev toCore {f : Format} (a : RNEPortaFloatStdlib.Bits f) : NondetFloatCore.Bits f := ⟨a.raw⟩
/-- Convert `NondetFloatCore.Bits f` to `RNEPortaFloatStdlib.Bits f`. -/
abbrev ofCore {f : Format} (a : NondetFloatCore.Bits f) : RNEPortaFloatStdlib.Bits f := ⟨a.raw⟩
end

public section
open Float.Model UnpackedFloat Soundness.Bridge ArchFloatHardwareEquiv RNEPortaFloatLattice

local notation "SBits" => RNEPortaFloatStdlib.Bits
local notation "CBits" => NondetFloatCore.Bits
private abbrev rvP := RV64GC.rv64gcPolicy

/-! ## Section 1: Carrier Bijections & Pure Bit Operations (All `Format`s) -/

theorem ofCore_toCore {f : Format} (a : SBits f) : ofCore (toCore a) = a := rfl
theorem toCore_ofCore {f : Format} (a : CBits f) : toCore (ofCore a) = a := rfl

section BitOps
variable {f : Format} (a b : SBits f)

theorem isNaN_eq : a.isNaN = (toCore a).isNaN := by
  have hepos : f.exponentBits ≠ 0 := by have := f.he; omega
  unfold RNEPortaFloatStdlib.Bits.isNaN RNEPortaFloatStdlib.Bits.unpack UnpackedFloat.unpack
    NondetFloatCore.Bits.isNaN NondetFloatCore.Bits.exp NondetFloatCore.Bits.mant
  dsimp only
  by_cases he : unpackExponent a.raw = -1#_
  · by_cases hm : unpackMantissa a.raw = 0#_ <;> simp [he, hm, UnpackedFloat.isNaN]
  · by_cases he0 : unpackExponent a.raw = 0#_
    · by_cases hm : unpackMantissa a.raw = 0#_ <;> simp [he0, hm, hepos, UnpackedFloat.isNaN]
    · simp [he, he0, UnpackedFloat.isNaN]

theorem isQNaN_eq : a.isQNaN = (toCore a).isQNaN := by
  simp only [RNEPortaFloatStdlib.Bits.isQNaN, NondetFloatCore.Bits.isQNaN,
    NondetFloatCore.Bits.mant, isNaN_eq]

theorem neg_eq : toCore (RNEPortaFloatStdlib.neg a) = RNEPortaFloat.neg (toCore a) := rfl

private theorem msb_bit_eq {x y : BitVec f.numBits}
    (h : ∀ i, i < f.numBits → x.getLsbD i = y.getLsbD i) :
    (⟨x⟩ : CBits f) = ⟨y⟩ := congrArg NondetFloatCore.Bits.mk (BitVec.eq_of_getLsbD_eq h)

theorem abs_eq : toCore (RNEPortaFloatStdlib.abs a) = RNEPortaFloat.abs (toCore a) := by
  have hpos : 0 < f.numBits := by simp [Format.numBits]; omega
  cases a with | mk raw =>
  refine msb_bit_eq fun i hi => ?_
  simp only [RNEPortaFloatStdlib.Bits.abs, RNEPortaFloatStdlib.Bits.neg,
    NondetFloatCore.Bits.signMask, BitVec.msb_eq_getLsbD_last]
  by_cases hmsb : raw.getLsbD (f.numBits - 1) = true <;>
    simp only [hmsb, ↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_intMin, hi, decide_true, Bool.true_and] <;>
    (by_cases hlast : i + 1 = f.numBits
     · have : i = f.numBits - 1 := by omega
       subst this; simp [hmsb, hlast]
     · simp [hlast])

theorem copysign_eq :
    toCore (RNEPortaFloatStdlib.copysign a b) = RNEPortaFloat.copysign (toCore a) (toCore b) := by
  have hpos : 0 < f.numBits := by simp [Format.numBits]; omega
  cases a with | mk x => cases b with | mk y =>
  refine msb_bit_eq fun i hi => ?_
  simp only [RNEPortaFloatStdlib.Bits.copysign, RNEPortaFloatStdlib.Bits.neg,
    NondetFloatCore.Bits.abs, NondetFloatCore.Bits.signMask, BitVec.msb_eq_getLsbD_last]
  by_cases h : x.getLsbD (f.numBits - 1) = y.getLsbD (f.numBits - 1) <;>
    simp only [h, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_xor, BitVec.getLsbD_intMin, hi, decide_true, Bool.true_and] <;>
    (by_cases hlast : i + 1 = f.numBits
     · have : i = f.numBits - 1 := by omega
       subst this; cases hx : x.getLsbD (f.numBits - 1) <;>
           cases hy : y.getLsbD (f.numBits - 1) <;> simp_all
     · simp [hlast])

theorem qnan_iff (Q : SBits f → Prop) :
    RNEPortaFloatStdlib.qnan Q ↔ NondetFloatCore.qnan (fun r => Q (ofCore r)) :=
  ⟨fun h r hr => h (ofCore r) (by rwa [isQNaN_eq]), fun h r hr =>
      h (toCore r) (by rwa [← isQNaN_eq])⟩

theorem qnan_core_iff (Q : CBits f → Prop) :
    NondetFloatCore.qnan Q ↔ RNEPortaFloatStdlib.qnan (fun r => Q (toCore r)) :=
  (qnan_iff (fun r => Q (toCore r))).symm

end BitOps

theorem inRange_iff (signed : Bool) (w : Nat) (t : Int) :
    RNEPortaFloatStdlib.InRange signed w t ↔ NondetFloatCore.InRange signed w t := Iff.rfl

theorem allows_iff {f : Format} (ws : RNEPortaFloatStdlib.WP (SBits f))
    (wc : NondetFloatCore.WP (CBits f))
    (h : ∀ Q, ws Q ↔ wc (fun r => Q (ofCore r))) (r : SBits f) :
    ws.Allows r ↔ wc.Allows (toCore r) :=
  ⟨fun ha Q hwc => ha (fun x => Q (toCore x)) ((h _).mpr hwc),
   fun ha Q hws => ha (fun x => Q (ofCore x)) ((h Q).mp hws)⟩

/-! ## Section 2: Master Bridge (`lift ↔ RNEPortaFloat.realize`) via `IEEEFloat.Core` -/

private theorem withWF {Q : Format → Prop} (f : Format) (hm : 2 ≤ f.mantissaBitsWithoutImplicit)
    (h : ∀ (g : IEEEFloat.Format) [g.IsWF], Q g.toCore) : Q f := by
  cases f with | mk m _ e he =>
  dsimp only at hm
  letI : (IEEEFloat.Format.mk e (m + 1)).IsWF := ⟨⟨he, by dsimp; omega⟩⟩
  exact h ⟨e, m + 1⟩

private theorem rv64gc_coreCompatible (g : IEEEFloat.Format) [g.IsWF] : rvP.CoreCompatible g where
  flushInput := rfl
  flushOutput := rfl
  lawful := RV64GC.rv64gcNaNRules_lawful
  nan1 a h := by
    simp [rvP, RV64GC.rv64gcPolicy, RV64GC.rv64gcNaNRules, h, RV64GC.canonicalQNaN,
      IEEEFloat.Core.isNaN_canonNaN]
  nan2 a b h := by
    cases ha : a.isNaN <;>
      simp_all [rvP, RV64GC.rv64gcPolicy, RV64GC.rv64gcNaNRules, RV64GC.canonicalQNaN,
          IEEEFloat.Core.isNaN_canonNaN]
  nan3 x y z h := by
    cases hx : x.isNaN <;> cases hy : y.isNaN <;>
      simp_all [rvP, RV64GC.rv64gcPolicy, RV64GC.rv64gcNaNRules, RV64GC.canonicalQNaN,
          IEEEFloat.Core.isNaN_canonNaN]

private theorem unpackExponent_packComponents (f : Format) (s : Sign)
    (e : BitVec f.exponentBits) (m : BitVec f.mantissaBitsWithoutImplicit) :
    unpackExponent (packComponents f s e m) = e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : ¬ (f.mantissaBitsWithoutImplicit + i < f.mantissaBitsWithoutImplicit) := by omega
  have h2 : f.mantissaBitsWithoutImplicit + i - f.mantissaBitsWithoutImplicit = i := by omega
  simp [unpackExponent, packComponents, BitVec.getLsbD_append, hi, h1, h2]

private theorem isNaN_pack_iff {g : IEEEFloat.Format} [g.IsWF] (u : UnpackedFloat) :
    IEEEFloat.Bits.isNaN (UnpackedFloat.pack g.toCore u : IEEEFloat.Bits g) = true ↔
        u = .notANumber := by
  rw [← isNaN_toCore (UnpackedFloat.pack g.toCore u : IEEEFloat.Bits g)]
  cases u with
  | notANumber =>
    have h := IEEEFloat.Core.isNaN_canonNaN (f := g)
    rw [← IEEEFloat.Core.pack_notANumber_eq] at h
    exact ⟨fun _ => rfl, fun _ => (isNaN_toCore _).trans h⟩
  | infinity _ => simp [NondetFloatCore.Bits.isNaN, NondetFloatCore.Bits.mant, UnpackedFloat.pack,
      packedInfinity]
  | zero _ => simp [NondetFloatCore.Bits.isNaN, NondetFloatCore.Bits.mant, UnpackedFloat.pack,
      packedZero]
  | finite _ _ _ _ =>
    simp only [NondetFloatCore.Bits.isNaN, NondetFloatCore.Bits.exp, NondetFloatCore.Bits.mant,
      UnpackedFloat.pack, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, reduceCtorEq, iff_false,
          not_and]
    have h2 : 1 < 2 ^ g.toCore.exponentBits := Nat.one_lt_two_pow (by have := g.toCore.he; omega)
    have hneg : (-1#g.toCore.exponentBits).toNat = 2 ^ g.toCore.exponentBits - 1 := by
      simp [BitVec.toNat_neg, Nat.mod_eq_of_lt h2]
    split
    · simp [packedInfinity]
    · split <;>
        (intro he; exfalso; rw [unpackExponent_packComponents] at he
         have h1 := congrArg BitVec.toNat he)
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hneg] at h1; omega
      · rw [BitVec.toNat_ofNat, Nat.zero_mod, hneg] at h1; omega

private theorem realize_nonnan_not_isNaN {f : Format} {idl : NondetFloatCore.Ideal} (hne : idl ≠
    .nan)
    {r : CBits f} (ha : (RNEPortaFloat.realize f idl).Allows r) : r.isNaN = false := by
  cases hn : r.isNaN
  · rfl
  · exfalso; have hv := (bits_isNaN_iff_val_eq_nan r).mp hn
    cases idl with
    | nan => exact hne rfl
    | inf s =>
      have := ha (· = NondetFloatCore.Bits.inf f s) rfl; subst this
      simp [NondetFloatCore.Bits.isNaN, NondetFloatCore.Bits.inf, NondetFloatCore.Bits.mant,
          packedInfinity] at hn
    | fin q zs =>
      have hr := ha (RNEPortaFloat.Rounds f q zs) fun _ h => h
      simp [RNEPortaFloat.Rounds, hv] at hr
    | sqrt x =>
      have hr := ha (RNEPortaFloat.SqrtRounds f x) fun _ h => h
      simp [RNEPortaFloat.SqrtRounds, hv] at hr

private theorem lift_iff_realize {g : IEEEFloat.Format} [g.IsWF]
    {idl : NondetFloatCore.Ideal} {u : UnpackedFloat} {x : IEEEFloat.Bits g}
    (hsound : ∀ Q, RNEPortaFloat.realize g.toCore idl Q → Q (ofIEEE x))
    (hcanon : IEEEFloat.Core.canon x = UnpackedFloat.pack g.toCore u)
    (Q : SBits g.toCore → Prop) :
    RNEPortaFloatStdlib.lift g.toCore u Q ↔ RNEPortaFloat.realize g.toCore idl (fun r =>
        Q (ofCore r)) := by
  by_cases hnan : idl = .nan
  · subst hnan
    have hqn : (ofIEEE x).isQNaN = true := hsound (fun r => r.isQNaN = true) fun _ h => h
    have hx : x.isNaN = true := (isNaN_toCore x).symm.trans ((Bool.and_eq_true _ _).mp hqn).1
    have hu : u = .notANumber := (isNaN_pack_iff u).mp ((IEEEFloat.Core.isNaN_of_canon_eq
        hcanon).symm.trans hx)
    subst hu; exact qnan_iff Q
  · have hnp : IEEEFloat.Bits.isNaN (UnpackedFloat.pack g.toCore u : IEEEFloat.Bits g) = false :=
      (IEEEFloat.Core.isNaN_of_canon_eq hcanon).symm.trans
        ((isNaN_toCore x).symm.trans (realize_nonnan_not_isNaN hnan hsound))
    have hu : u ≠ .notANumber := fun h => by
      rw [h, (isNaN_pack_iff (g := g) .notANumber).mpr rfl] at hnp; cases hnp
    have hlift : RNEPortaFloatStdlib.lift g.toCore u Q ↔ Q (ofCore (ofIEEE x)) := by
      rw [IEEEFloat.Core.eq_of_canon_eq hcanon hnp]
      cases u with | notANumber => exact absurd rfl hu | _ => rfl
    rw [hlift]
    refine ⟨fun hq => ?_, fun h => hsound _ h⟩
    cases idl with
    | nan => exact absurd rfl hnan
    | inf s =>
      simpa [RNEPortaFloat.realize, hsound (· = NondetFloatCore.Bits.inf g.toCore s) rfl] using hq
    | fin _ _ | sqrt _ =>
      intro r hr; simpa [rnePorta_realize_unique hnan (fun _ hQ => hQ r hr) hsound] using hq

/-! ## Section 3: Arithmetic, `convert`, and `ofInt` -/

theorem add_iff {f : Format} (a b : SBits f) (Q : SBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.add a b Q ↔ RNEPortaFloat.add (toCore a) (toCore b) (fun r =>
        Q (ofCore r)) := by
  revert a b Q; apply withWF f hm; intro g _ a b Q
  exact lift_iff_realize (rnePorta_rv64gc_fadd_sound a.raw b.raw)
    (IEEEFloat.Core.add_eq (rv64gc_coreCompatible g) a.raw b.raw) Q

theorem sub_iff {f : Format} (a b : SBits f) (Q : SBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.sub a b Q ↔ RNEPortaFloat.sub (toCore a) (toCore b) (fun r =>
        Q (ofCore r)) := by
  revert a b Q; apply withWF f hm; intro g _ a b Q
  exact lift_iff_realize (rnePorta_rv64gc_fsub_sound a.raw b.raw)
    (IEEEFloat.Core.sub_eq (rv64gc_coreCompatible g) a.raw b.raw) Q

theorem mul_iff {f : Format} (a b : SBits f) (Q : SBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.mul a b Q ↔ RNEPortaFloat.mul (toCore a) (toCore b) (fun r =>
        Q (ofCore r)) := by
  revert a b Q; apply withWF f hm; intro g _ a b Q
  exact lift_iff_realize (rnePorta_rv64gc_fmul_sound a.raw b.raw)
    (IEEEFloat.Core.mul_eq (rv64gc_coreCompatible g) a.raw b.raw) Q

theorem nmul_iff {f : Format} (a b : SBits f) (Q : SBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.nmul a b Q ↔ RNEPortaFloat.nmul (toCore a) (toCore b) (fun r =>
        Q (ofCore r)) :=
  mul_iff a.neg b Q hm

theorem div_iff {f : Format} (a b : SBits f) (Q : SBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.div a b Q ↔ RNEPortaFloat.div (toCore a) (toCore b) (fun r =>
        Q (ofCore r)) := by
  revert a b Q; apply withWF f hm; intro g _ a b Q
  exact lift_iff_realize (rnePorta_rv64gc_fdiv_sound a.raw b.raw)
    (IEEEFloat.Core.div_eq (rv64gc_coreCompatible g) a.raw b.raw) Q

theorem sqrt_iff {f : Format} (a : SBits f) (Q : SBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.sqrt a Q ↔ RNEPortaFloat.sqrt (toCore a) (fun r => Q (ofCore r)) := by
  revert a Q; apply withWF f hm; intro g _ a Q
  exact lift_iff_realize (rnePorta_rv64gc_fsqrt_sound a.raw)
    (IEEEFloat.Core.sqrt_eq (rv64gc_coreCompatible g) a.raw) Q

theorem fma_iff {f : Format} (x y z : SBits f) (Q : SBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.fma x y z Q ↔
      RNEPortaFloat.fma (toCore x) (toCore y) (toCore z) (fun r => Q (ofCore r)) := by
  revert x y z Q; apply withWF f hm; intro g _ x y z Q
  exact lift_iff_realize (rnePorta_rv64gc_fmadd_sound x.raw y.raw z.raw)
    (IEEEFloat.Core.fma_eq (rv64gc_coreCompatible g) x.raw y.raw z.raw) Q

private theorem convert_canon_eq {src dst : IEEEFloat.Format} [src.IsWF] [dst.IsWF]
    (a : IEEEFloat.Bits src) :
    IEEEFloat.Core.canon (IEEEFloat.Spec.convert rvP .nearestEven src dst a).1 =
      (UnpackedFloat.pack dst.toCore (match UnpackedFloat.unpack src.toCore a with
        | .finite s m e _ => round dst.toCore s m e | u => u) : IEEEFloat.Bits dst) := by
  rw [IEEEFloat.Core.unpack_eq]
  unfold IEEEFloat.Spec.convert IEEEFloat.Policy.unpack1
  rw [show rvP.convertHook .nearestEven src dst a = none from rfl,
      show rvP.flushInput src = none from rfl]
  dsimp only
  cases hd : IEEEFloat.decode a with
  | nan _ _ =>
    simp only [IEEEFloat.Core.ofValue_nan, rvP, RV64GC.rv64gcPolicy, RV64GC.rv64gcNaNRules,
        RV64GC.canonicalQNaN]
    exact IEEEFloat.Core.canon_of_isNaN IEEEFloat.Core.isNaN_canonNaN
  | inf s =>
    simp only [IEEEFloat.Core.ofValue_inf]
    rw [IEEEFloat.Core.canon_of_not_isNaN
      (by unfold IEEEFloat.Bits.isNaN; rw [IEEEFloat.decode_encode (v :=
          IEEEFloat.Value.inf s) trivial]; rfl)]
    exact (IEEEFloat.Core.pack_infinity_eq (f := dst) s).symm
  | finite s be m =>
    by_cases hsig : (IEEEFloat.Value.finite s be m : IEEEFloat.Value src).sig = 0
    · obtain ⟨rfl, rfl⟩ := IEEEFloat.Core.sig_eq_zero.mp hsig
      simp only [IEEEFloat.Core.ofValue_zero, IEEEFloat.Value.sign, IEEEFloat.Core.rat_zero]
      rw [IEEEFloat.Core.policy_finite_fst (P := rvP) rfl, IEEEFloat.Core.finite_zero_rat,
        IEEEFloat.Core.canon_of_not_isNaN (by
          unfold IEEEFloat.Bits.isNaN
          rw [IEEEFloat.decode_encode (v := IEEEFloat.Value.zero s) (by
            unfold IEEEFloat.Value.zero IEEEFloat.Value.Valid IEEEFloat.Format.maxBExp
            have hne : dst.e ≠ 0 := by have := (inferInstance : dst.IsWF).wf.1; omega
            have := Nat.one_lt_two_pow (n := dst.e) hne
            exact ⟨by omega, Nat.two_pow_pos _⟩)]
          rfl)]
      exact (IEEEFloat.Core.pack_zero_eq (f := dst) s).symm
    · rw [IEEEFloat.Core.ofValue_finite hsig]
      simp only [IEEEFloat.Value.sign]
      rw [IEEEFloat.Core.policy_finite_fst (P := rvP) rfl,
        ← IEEEFloat.Core.ref_round_eq_finite s (Nat.pos_of_ne_zero hsig) Nat.one_pos
          (IEEEFloat.Value.finite s be m : IEEEFloat.Value src).qexp
          (by rw [IEEEFloat.Core.rat_finite]; grind)]
      erw [← IEEEFloat.Core.pack_round (f := dst) s (Nat.pos_of_ne_zero hsig)]
      exact IEEEFloat.Core.canon_pack _

theorem convert_iff {src dst : Format} (a : SBits src) (Q : SBits dst → Prop)
    (hsrc : 2 ≤ src.mantissaBitsWithoutImplicit := by decide)
    (hdst : 2 ≤ dst.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.convert a Q ↔ RNEPortaFloat.convert (toCore a) (fun r => Q (ofCore r)) := by
  revert a Q; apply withWF src hsrc; intro gs _; apply withWF dst hdst; intro gd _ a Q
  exact lift_iff_realize (rnePorta_rv64gc_fcvt_sound a.raw) (convert_canon_eq a.raw) Q

theorem ofInt_iff {f : Format} (n : Int) (Q : SBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    Q (RNEPortaFloatStdlib.ofInt n) ↔ RNEPortaFloat.ofInt n (fun r => Q (ofCore r)) := by
  revert Q; apply withWF f hm; intro g _ Q
  have hsound := rnePorta_rv64gc_ofInt_sound (f := g) n
  have hme : RNEPortaFloatStdlib.ofInt (f := g.toCore) n =
      ofCore (ofIEEE (IEEEFloat.Spec.ofInt rvP g .nearestEven n).1) := by
    simp [RNEPortaFloatStdlib.ofInt, IEEEFloat.Core.ofInt_eq (P := rvP) (f := g) rfl n]
  rw [hme]
  exact ⟨fun hq r hr => by
    simpa [rnePorta_realize_unique (id := .fin n (some false)) (by simp) (fun _ hQ =>
      hQ r hr) hsound] using hq,
    fun h => hsound _ h⟩

theorem ofInt_rounds {f : Format} (n : Int) (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.Rounds f n (some false) (toCore (RNEPortaFloatStdlib.ofInt n)) :=
  (ofInt_iff n (fun r => RNEPortaFloat.Rounds f n (some false) (toCore r)) hm).mpr fun _ h => h

/-! ## Section 4: `compare`, `minMax`, `min`, `max` -/

theorem compare_eq {f : Format} (a b : SBits f)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.compare a b = RNEPortaFloat.compare (toCore a) (toCore b) := by
  revert a b; apply withWF f hm; intro g _ a b
  exact (IEEEFloat.Core.compare_eq (f :=
      g) a.raw b.raw).symm.trans (val_cmp_eq_cmp a.raw b.raw).symm

theorem minMax_iff {f : Format} (isMax : Bool) (a b : SBits f) (Q : SBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.minMax isMax a b Q ↔
      RNEPortaFloat.minMax isMax (toCore a) (toCore b) (fun r => Q (ofCore r)) := by
  simp only [RNEPortaFloatStdlib.minMax, RNEPortaFloat.minMax, isNaN_eq, compare_eq a b hm]
  split
  · simp only [qnan_iff]
  · cases RNEPortaFloat.compare (toCore a) (toCore b) with
    | none => rfl
    | some o => cases o <;> cases isMax <;> rfl

theorem min_iff {f : Format} (a b : SBits f) (Q : SBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.min a b Q ↔ RNEPortaFloat.min (toCore a) (toCore b) (fun r =>
        Q (ofCore r)) :=
  minMax_iff false a b Q hm

theorem max_iff {f : Format} (a b : SBits f) (Q : SBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.max a b Q ↔ RNEPortaFloat.max (toCore a) (toCore b) (fun r =>
        Q (ofCore r)) :=
  minMax_iff true a b Q hm

/-! ## Section 5: `toInt?`, `toIntTrunc?`, `toInt`, `toIntTrunc` -/

private theorem roundToIntRNE_eq_roundInt {g : IEEEFloat.Format} [g.IsWF] (s : Bool) (be m : Nat) :
    RNEPortaFloatStdlib.roundToIntRNE (IEEEFloat.Core.sgn s)
      (IEEEFloat.Value.finite s be m : IEEEFloat.Value g).sig
      (IEEEFloat.Value.finite s be m : IEEEFloat.Value g).qexp =
      IEEEFloat.Spec.roundInt g .nearestEven (.finite s be m) := by
  let M := (IEEEFloat.Value.finite s be m : IEEEFloat.Value g).sig
  let e := (IEEEFloat.Value.finite s be m : IEEEFloat.Value g).qexp
  change RNEPortaFloatStdlib.roundToIntRNE (IEEEFloat.Core.sgn s) M e = _
  unfold RNEPortaFloatStdlib.roundToIntRNE decreaseExponent shiftToExponent; simp only
  have hsh := IEEEFloat.Core.describes_shiftRight Nat.one_pos
    (IEEEFloat.Core.describes_exact (M <<< (e - 0).toNat)) (0 - (e - ((e - 0).toNat : Int))).toNat
  rw [Nat.one_mul] at hsh
  have hD : 0 < 2 ^ (0 - (e - ((e - 0).toNat : Int))).toNat := Nat.two_pow_pos _
  rw [IEEEFloat.Core.roundedMantissa_eq hD hsh s, IEEEFloat.Ref.roundDiv_fst _ _ _ _ hD,
      IEEEFloat.Core.apply_sgn]
  have hq : ((M <<< (e - 0).toNat : Nat) : Rat) / (2 ^ (0 - (e - ((e - 0).toNat : Int))).toNat :
      Nat) =
      (M : Rat) * (2 : Rat) ^ e := by
    rw [Nat.shiftLeft_eq, Rat.natCast_mul]
    by_cases he : 0 ≤ e
    · rw [show (0 - (e - ((e - 0).toNat : Int))).toNat = 0 by lia,
        show (e - 0).toNat = e.toNat by lia,
        Nat.pow_zero, IEEEFloat.RatPow.natCast_two_pow, show (e.toNat : Int) = e by lia]; grind
    · rw [show (e - 0).toNat = 0 by lia,
        show (0 - (e - ((0 : Nat) : Int))).toNat = (-e).toNat by lia,
        Nat.pow_zero, IEEEFloat.RatPow.natCast_two_pow, show ((-e).toNat : Int) = -e by lia]
      have hmul : (2 : Rat) ^ (-e) * (2 : Rat) ^ e = 1 := by
        rw [← IEEEFloat.RatPow.two_zpow_add, show -e + e = 0 by omega]; rfl
      have hpos : (2 : Rat) ^ (-e) ≠ 0 := by have := IEEEFloat.RatPow.two_zpow_pos (-e); grind
      grind
  have hrat : (IEEEFloat.Value.finite s be m : IEEEFloat.Value g).rat =
      IEEEFloat.Value.signRat s * ((M : Rat) * (2 : Rat) ^ e) := by
        rw [IEEEFloat.Core.rat_finite, Rat.mul_assoc]
  rw [hq]; unfold IEEEFloat.Spec.roundInt
  cases s <;> simp only [hrat, IEEEFloat.Value.sign, IEEEFloat.Value.signRat, Bool.false_eq_true,
      ↓reduceIte] <;>
    congr 2 <;> grind

private theorem rat_floor_zero : (0 : Rat).floor = 0 := by
  have := Rat.le_floor_iff.mpr (Rat.le_refl (a := (0 : Rat)))
  have := Rat.floor_lt_iff.mpr (show (0 : Rat) < ((1 : Int) : Rat) by decide); omega

private theorem toIntBy?_eq {f : Format} {rndS : Sign → Nat → Int → Int} {rndC : Rat → Int}
    (h0 : rndC 0 = 0)
    (hfin : ∀ (g : IEEEFloat.Format) [g.IsWF] (a : IEEEFloat.Bits g) (s : Bool) (be m : Nat),
      IEEEFloat.decode a = .finite s be m →
      (IEEEFloat.Value.finite s be m : IEEEFloat.Value g).sig ≠ 0 →
      rndS (IEEEFloat.Core.sgn s) (IEEEFloat.Value.finite s be m : IEEEFloat.Value g).sig
        (IEEEFloat.Value.finite s be m : IEEEFloat.Value g).qexp =
        rndC (IEEEFloat.Value.finite s be m : IEEEFloat.Value g).rat)
    (signed : Bool) (w : Nat) (a : SBits f) (hm : 2 ≤ f.mantissaBitsWithoutImplicit) :
    RNEPortaFloatStdlib.toIntBy? rndS signed w a = RNEPortaFloat.toIntBy? rndC signed w (toCore
        a) := by
  have ite_eq : ∀ {t₁ t₂ : Int}, t₁ = t₂ →
      (if RNEPortaFloatStdlib.InRange signed w t₁ then some (BitVec.ofInt w t₁) else none) =
      if NondetFloatCore.InRange signed w t₂ then some (BitVec.ofInt w t₂) else none := by
    intro t₁ t₂ h; subst h; by_cases hr : RNEPortaFloatStdlib.InRange signed w t₁
    · simp [hr, (inRange_iff signed w t₁).mp hr]
    · simp [hr, mt (inRange_iff signed w t₁).mpr hr]
  revert a; apply withWF f hm; intro g _ a
  unfold RNEPortaFloatStdlib.toIntBy? RNEPortaFloatStdlib.Bits.unpack RNEPortaFloat.toIntBy?
  have hunp : UnpackedFloat.unpack g.toCore a.raw = IEEEFloat.Core.ofValue (IEEEFloat.decode (f :=
      g) a.raw) :=
    IEEEFloat.Core.unpack_eq (f := g) a.raw
  rw [hunp, show (toCore a).toRat? = IEEEFloat.Bits.toRat? (f := g) a.raw from toRat?_toCore a.raw]
  unfold IEEEFloat.Bits.toRat?
  cases hd : IEEEFloat.decode (f := g) a.raw with
  | nan _ _ => simp [IEEEFloat.Core.ofValue_nan, IEEEFloat.Value.toRat?]
  | inf _ => simp [IEEEFloat.Core.ofValue_inf, IEEEFloat.Value.toRat?]
  | finite s be m =>
    rw [IEEEFloat.Value.toRat?_finite, ← IEEEFloat.Core.rat_finite]; simp only [Option.bind_some]
    by_cases hsig : (IEEEFloat.Value.finite s be m : IEEEFloat.Value g).sig = 0
    · obtain ⟨rfl, rfl⟩ := IEEEFloat.Core.sig_eq_zero.mp hsig
      rw [IEEEFloat.Core.ofValue_zero, IEEEFloat.Core.rat_zero]; exact ite_eq h0.symm
    · rw [IEEEFloat.Core.ofValue_finite hsig]; exact ite_eq (hfin g a.raw s be m hd hsig)

theorem toInt?_eq {f : Format} (signed : Bool) (w : Nat) (a : SBits f)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.toInt? signed w a = RNEPortaFloat.toInt? signed w (toCore a) :=
  toIntBy?_eq
    (by unfold RNEPortaFloat.intRoundRNE; simp [rat_floor_zero]; grind)
    (fun g _ _ s be m _ _ => by
      rw [roundToIntRNE_eq_roundInt s be m, intRoundRNE_eq_eval,
        ArchFloatHardwareEquiv.roundInt_eq_intRoundModeEval]; rfl)
    signed w a hm

theorem toIntTrunc?_eq {f : Format} (signed : Bool) (w : Nat) (a : SBits f)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.toIntTrunc? signed w a = RNEPortaFloat.toIntTrunc? signed w (toCore a) :=
  toIntBy?_eq
    (by simp [NondetFloatCore.ratTrunc, rat_floor_zero])
    (fun g _ b s be m hd hsig => by
      have htr : NondetFloatCore.ratTrunc (IEEEFloat.Value.finite s be m : IEEEFloat.Value g).rat =
          IEEEFloat.Spec.truncate g (.finite s be m) := by
        have := ArchFloatHardwareEquiv.roundInt_eq_intRoundModeEval (f :=
            g) .towardZero (.finite s be m)
        simpa [IEEEFloat.Spec.roundInt, ArchFloatHardwareEquiv.toMode,
            SpecEval.intRoundModeEval] using this.symm
      have htu := IEEEFloat.Core.toInt_unpack (f := g) 0 0 b
      rw [IEEEFloat.Core.unpack_eq, hd, IEEEFloat.Core.ofValue_finite hsig] at htu
      rw [htr]; simpa [UnpackedFloat.toInt] using htu)
    signed w a hm

theorem toInt_iff {f : Format} (signed : Bool) (w : Nat) (a : SBits f)
    (Q : BitVec w → Prop) (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.toInt signed w a Q ↔ RNEPortaFloat.toInt signed w (toCore a) Q := by
  simp only [RNEPortaFloatStdlib.toInt, RNEPortaFloat.toInt, toInt?_eq signed w a hm]

theorem toIntTrunc_iff {f : Format} (signed : Bool) (w : Nat) (a : SBits f)
    (Q : BitVec w → Prop) (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloatStdlib.toIntTrunc signed w a Q ↔ RNEPortaFloat.toIntTrunc signed w (toCore a) Q :=
        by
  simp only [RNEPortaFloatStdlib.toIntTrunc, RNEPortaFloat.toIntTrunc, toIntTrunc?_eq signed w a hm]

/-! ## Section 6: Core-to-Stdlib Dual Equivalences -/

theorem add_core_iff {f : Format} (a b : CBits f) (Q : CBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.add a b Q ↔ RNEPortaFloatStdlib.add (ofCore a) (ofCore b) (fun r =>
        Q (toCore r)) :=
  (add_iff (ofCore a) (ofCore b) (fun r => Q (toCore r)) hm).symm
theorem sub_core_iff {f : Format} (a b : CBits f) (Q : CBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.sub a b Q ↔ RNEPortaFloatStdlib.sub (ofCore a) (ofCore b) (fun r =>
        Q (toCore r)) :=
  (sub_iff (ofCore a) (ofCore b) (fun r => Q (toCore r)) hm).symm
theorem mul_core_iff {f : Format} (a b : CBits f) (Q : CBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.mul a b Q ↔ RNEPortaFloatStdlib.mul (ofCore a) (ofCore b) (fun r =>
        Q (toCore r)) :=
  (mul_iff (ofCore a) (ofCore b) (fun r => Q (toCore r)) hm).symm
theorem nmul_core_iff {f : Format} (a b : CBits f) (Q : CBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.nmul a b Q ↔ RNEPortaFloatStdlib.nmul (ofCore a) (ofCore b) (fun r =>
        Q (toCore r)) :=
  (nmul_iff (ofCore a) (ofCore b) (fun r => Q (toCore r)) hm).symm
theorem div_core_iff {f : Format} (a b : CBits f) (Q : CBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.div a b Q ↔ RNEPortaFloatStdlib.div (ofCore a) (ofCore b) (fun r =>
        Q (toCore r)) :=
  (div_iff (ofCore a) (ofCore b) (fun r => Q (toCore r)) hm).symm
theorem sqrt_core_iff {f : Format} (a : CBits f) (Q : CBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.sqrt a Q ↔ RNEPortaFloatStdlib.sqrt (ofCore a) (fun r => Q (toCore r)) :=
  (sqrt_iff (ofCore a) (fun r => Q (toCore r)) hm).symm
theorem fma_core_iff {f : Format} (x y z : CBits f) (Q : CBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.fma x y z Q ↔
      RNEPortaFloatStdlib.fma (ofCore x) (ofCore y) (ofCore z) (fun r => Q (toCore r)) :=
  (fma_iff (ofCore x) (ofCore y) (ofCore z) (fun r => Q (toCore r)) hm).symm
theorem convert_core_iff {src dst : Format} (a : CBits src) (Q : CBits dst → Prop)
    (hsrc : 2 ≤ src.mantissaBitsWithoutImplicit := by decide)
    (hdst : 2 ≤ dst.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.convert a Q ↔ RNEPortaFloatStdlib.convert (ofCore a) (fun r => Q (toCore r)) :=
  (convert_iff (ofCore a) (fun r => Q (toCore r)) hsrc hdst).symm
theorem ofInt_core_iff {f : Format} (n : Int) (Q : CBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.ofInt n Q ↔ Q (toCore (RNEPortaFloatStdlib.ofInt n)) :=
  (ofInt_iff n (fun r => Q (toCore r)) hm).symm
theorem minMax_core_iff {f : Format} (isMax : Bool) (a b : CBits f) (Q : CBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.minMax isMax a b Q ↔
      RNEPortaFloatStdlib.minMax isMax (ofCore a) (ofCore b) (fun r => Q (toCore r)) :=
  (minMax_iff isMax (ofCore a) (ofCore b) (fun r => Q (toCore r)) hm).symm
theorem min_core_iff {f : Format} (a b : CBits f) (Q : CBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.min a b Q ↔ RNEPortaFloatStdlib.min (ofCore a) (ofCore b) (fun r =>
        Q (toCore r)) :=
  (min_iff (ofCore a) (ofCore b) (fun r => Q (toCore r)) hm).symm
theorem max_core_iff {f : Format} (a b : CBits f) (Q : CBits f → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.max a b Q ↔ RNEPortaFloatStdlib.max (ofCore a) (ofCore b) (fun r =>
        Q (toCore r)) :=
  (max_iff (ofCore a) (ofCore b) (fun r => Q (toCore r)) hm).symm
theorem toInt_core_iff {f : Format} (signed : Bool) (w : Nat) (a : CBits f) (Q : BitVec w → Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.toInt signed w a Q ↔ RNEPortaFloatStdlib.toInt signed w (ofCore a) Q :=
  (toInt_iff signed w (ofCore a) Q hm).symm
theorem toIntTrunc_core_iff {f : Format} (signed : Bool) (w : Nat) (a : CBits f) (Q : BitVec w →
    Prop)
    (hm : 2 ≤ f.mantissaBitsWithoutImplicit := by decide) :
    RNEPortaFloat.toIntTrunc signed w a Q ↔ RNEPortaFloatStdlib.toIntTrunc signed w (ofCore a) Q :=
  (toIntTrunc_iff signed w (ofCore a) Q hm).symm

end
end RNEPortaFloatStdlibEquiv
