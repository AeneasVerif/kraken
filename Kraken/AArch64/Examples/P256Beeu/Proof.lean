module

public import Kraken.AArch64.AAPCS64
public import Kraken.AArch64.Examples.P256Beeu.Program
public import Kraken.AArch64.OmniSemantics
public import Kraken.ToBytes
import Kraken.AArch64.Sep
import Kraken.SeparationTactics
import Kraken.Tactics

/-!
# Internal Proof of BoringSSL's `beeu_mod_inverse_vartime`

Helper lemmas, symbolic execution of basic blocks, inner shift loops, outer `tailrec_loop`,
reduction loop, and epilogue proofs supporting `Kraken.AArch64.Examples.P256Beeu`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Std.ExtHashMap

namespace Examples.P256Beeu

-- Each theorem binds `[PACFunction] [SymbolResolver]` itself: a section `variable` would also be
-- included in theorems that do not mention it.
@[expose] public def prologue : Program := (beeu_mod_inverse_vartime.drop 1).take 26
@[expose] public def mainLoop : Program := (beeu_mod_inverse_vartime.drop 27).take 96
@[expose] public def postLoop : Program := (beeu_mod_inverse_vartime.drop 123).take 29
@[expose] public def finish : Program := (beeu_mod_inverse_vartime.drop 152).take 8

def slice (i j : Nat) : Program := (beeu_mod_inverse_vartime.drop i).take (j - i)
def reductionLoop : Program := slice 128 140

def val256 (w0 w1 w2 w3 : UInt64) : Int :=
  w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat

def val320 (w0 w1 w2 w3 w4 : UInt64) : Int :=
  val256 w0 w1 w2 w3 + 2 ^ 256 * w4.toNat

public def beeuB (r : Reg64s) : Int := val256 r.X25 r.X26 r.X27 r.X28
public def beeuA (r : Reg64s) : Int := val256 r.X21 r.X22 r.X23 r.X24
public def beeuN (r : Reg64s) : Int := val256 r.X0 r.X1 r.X2 r.X30
public def beeuX (r : Reg64s) : Int := val320 r.X3 r.X4 r.X5 r.X6 r.X7
public def beeuY (r : Reg64s) : Int := val320 r.X8 r.X9 r.X10 r.X11 r.X12

public structure CoreEq (s s' : MachineData) : Prop where
  dmem : s'.dmem = s.dmem
  sp : s'.regs.SP = s.regs.SP
  x29 : s'.regs.X29 = s.regs.X29
  n : beeuN s'.regs = beeuN s.regs

def PairAt (w1 w2 : UInt64) (a : BitVec 64) : DataMem → Prop :=
  Eq (w1.At a) ⋆ Eq (w2.At (a + 8#64))

public def StackFrame (r₀ : Reg64s) (sp' : BitVec 64) : DataMem → Prop :=
  PairAt r₀.X29 r₀.X30 sp' ⋆
  PairAt r₀.X19 r₀.X20 (sp' + 16#64) ⋆
  PairAt r₀.X21 r₀.X22 (sp' + 32#64) ⋆
  PairAt r₀.X23 r₀.X24 (sp' + 48#64) ⋆
  PairAt r₀.X25 r₀.X26 (sp' + 64#64) ⋆
  PairAt r₀.X27 r₀.X28 (sp' + 80#64) ⋆
  PairAt r₀.X0 r₀.X2 (sp' + 96#64)

structure ShiftRel (N u v u' v' : Int) (k : Nat) : Prop where
  u_eq : (2 : Int) ^ k * u' = u
  v_mod : ((2 : Int) ^ k * v') % N = v % N
  v_le : (2 : Int) ^ k * v' ≤ v + ((2 : Int) ^ k - 1) * N
  v_lt : v' < 2 ^ 319
  even_in : u % 2 = 0 → 1 ≤ k
  even_out : u' % 2 = 0 → k = 63

structure BeeuInv (a N : Int) (σ τ : Nat) (B A X Y : Int) : Prop where
  gcd_eq : Int.gcd A B = Int.gcd a N
  B_nonneg : 0 ≤ B
  A_pos : 0 < A
  X_inv : (a * X - B) % N = 0
  Y_inv : (a * Y + A) % N = 0
  B_shifted : (2 : Int) ^ σ * B ≤ N
  A_shifted : (2 : Int) ^ τ * A ≤ N
  X_lt : X < 2 * (N * (σ + τ + 2 : Int))
  X_lt_odd : B % 2 = 1 → X < N * (σ + τ + 2 : Int)
  Y_lt : Y < 2 * (N * (σ + τ + 2 : Int))
  Y_lt_odd : A % 2 = 1 → Y < N * (σ + τ + 2 : Int)

inductive Side | bx | ay

def Side.other : Side → Side | .bx => .ay | .ay => .bx
def Side.u : Side → Reg64s → Int | .bx => beeuB | .ay => beeuA
def Side.u0 : Side → Reg64s → UInt64 | .bx => Reg64s.X25 | .ay => Reg64s.X21
def Side.v : Side → Reg64s → Int | .bx => beeuX | .ay => beeuY
def Side.shift256 : Side → Program | .bx => slice 36 48 | .ay => slice 68 80
def Side.condAdd : Side → Program | .bx => slice 49 56 | .ay => slice 81 88
def Side.shift1 : Side → Program | .bx => slice 56 62 | .ay => slice 88 94
def Side.shiftLoop : Side → Program | .bx => slice 48 63 | .ay => slice 80 95
def Side.shiftPhase : Side → Program | .bx => slice 33 64 | .ay => slice 65 96

theorem CoreEq.trans {s₁ s₂ s₃ : MachineData} (h₁ : CoreEq s₁ s₂) (h₂ : CoreEq s₂ s₃) :
    CoreEq s₁ s₃ :=
  ⟨h₂.dmem.trans h₁.dmem, h₂.sp.trans h₁.sp, h₂.x29.trans h₁.x29, h₂.n.trans h₁.n⟩

theorem start_eq_addrOf_zero (p : Program) [l : Layout p] :
    l.start = p.toExecutable.addrOf 0 :=
  (p.toExecutable.addrOf_zero).symm

theorem addrOf_take (p₁ p₂ : Program) [l : Layout (p₁ ++ p₂)] {i : Nat} (hi : i ≤ p₁.length) :
    (letI := l.take p₁; p₁.toExecutable.addrOf i) = (p₁ ++ p₂).toExecutable.addrOf i := by
  letI := l.take p₁
  simp only [Kraken.Executable.addrOf, Kraken.Program.sizeBefore_toExecutable,
    List.take_append_of_le_length hi]
  refine congrArg (l.start + Int64.ofNat ·) (congrArg List.sum (List.ext_getElem? fun j => ?_))
  grind [Layout.size_take]

theorem step_fragment [PACFunction] [SymbolResolver] {p sub : Program} [layout : WellFormedLayout p]
    {k : Nat} (k' : Nat) {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {s : MachineData} {Q : MachineState → Prop}
    (hs : ∀ [WellFormedLayout sub], FragmentSpec sub Pre Post)
    (hk' : k + sub.length = k')
    (hdrop : (p.drop k).take sub.length = sub)
    (hbound : sub.LabelClosed)
    (hk : k ≤ p.length)
    (hpre : Pre s)
    (hcont : ∀ s', Post s s' → Eventually (step1 p.toExecutable) Q ⟨s', p.toExecutable.addrOf k'⟩) :
    Eventually (step1 p.toExecutable) Q ⟨s, p.toExecutable.addrOf k⟩ := by
  subst hk'
  have hsplit : p = (p.take k ++ sub) ++ p.drop (k + sub.length) := by
    grind [List.take_append_drop, List.drop_drop]
  have hlen : (p.take k).length = k := List.length_take_of_le hk
  generalize p.take k = pre at hsplit hlen
  generalize p.drop (k + sub.length) = post at hsplit
  subst hsplit hlen
  letI l_pm : WellFormedLayout (pre ++ sub) := layout.take (pre ++ sub)
  letI l_sub : WellFormedLayout sub := l_pm.drop pre
  have haddr : ∀ i ≤ sub.length,
      sub.toExecutable.addrOf i =
        ((pre ++ sub) ++ post).toExecutable.addrOf (pre.length + i) := fun i hi =>
    (Kraken.Program.addrOf_drop pre sub i (l := l_pm.toLayout)).trans
      (addrOf_take (pre ++ sub) post (l := layout.toLayout)
        (by simp only [List.length_append]; omega))
  have hsub_labels : sub.toExecutable.labels ⊆ ((pre ++ sub) ++ post).toExecutable.labels :=
    fun lbl addr ha =>
      Kraken.labels_append_left_subset (pre ++ sub) post lbl addr
        (Kraken.labels_append_right_subset pre sub lbl addr ha)
  have hev := Eventually.mono_of_zeroSizePrefix hsub_labels hbound
    (fun pc hpc => by
      rw [Kraken.Program.directivesAtAddress_append_left (pre ++ sub) post pc
        (Kraken.Program.containsAddr_append_right pre sub pc hpc)]
      exact Kraken.Program.directivesAtAddress_append_right pre sub pc hpc)
    (@hs l_sub s hpre)
  dsimp only [FragmentSpec, Kraken.FragmentSpec, Kraken.CallSpec] at hev
  rw [start_eq_addrOf_zero sub, haddr 0 (Nat.zero_le _), Nat.add_zero] at hev
  refine eventually_trans _ _ _ _ hev ?_
  rintro ⟨s', pc'⟩ ⟨rfl, hp⟩
  dsimp only at hp ⊢
  rw [haddr sub.length (Nat.le_refl _)]
  exact hcont s' hp

theorem effects_all_ite {post : MachineState → Prop} {c : Bool} {e1 e2 : Effects}
    (ht : c = true → e1.All post) (hf : c = false → e2.All post) :
    (if c = true then e1 else e2).All post :=
  match c with | true => ht rfl | false => hf rfl

theorem val256_nonneg (w0 w1 w2 w3 : UInt64) : 0 ≤ val256 w0 w1 w2 w3 := by
  dsimp only [val256]; omega

theorem val256_lt (w0 w1 w2 w3 : UInt64) : val256 w0 w1 w2 w3 < 2 ^ 256 := by
  grind [val256]

theorem val256_eq_zero_iff (w0 w1 w2 w3 : UInt64) :
    val256 w0 w1 w2 w3 = 0 ↔
      (w0.toBitVec ||| w1.toBitVec ||| w2.toBitVec ||| w3.toBitVec) = 0#64 := by
  simp only [BitVec.or_eq_zero_iff, val256]
  simp only [BitVec.toNat_eq, UInt64.toNat_toBitVec, BitVec.toNat_ofNat]
  omega

theorem val256_eq_one_iff (w0 w1 w2 w3 : UInt64) :
    val256 w0 w1 w2 w3 = 1 ↔
      (w0.toBitVec - 1#64 ||| w1.toBitVec ||| w2.toBitVec ||| w3.toBitVec) = 0#64 := by
  simp only [BitVec.or_eq_zero_iff, BitVec.sub_eq_iff_eq_add, BitVec.zero_add, val256]
  simp only [BitVec.toNat_eq, UInt64.toNat_toBitVec, BitVec.toNat_ofNat]
  omega

theorem getLsbD_zero_iff (x : UInt64) : x.toBitVec.getLsbD 0 = true ↔ (x.toNat : Int) % 2 = 1 := by
  simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_true_eq, UInt64.toNat_toBitVec]
  omega

theorem toNat_funnel (lo hi : BitVec 64) {k m : Nat} (hkm : k + m = 64) :
    ((lo >>> k) ||| (hi <<< m)).toNat = lo.toNat / 2 ^ k + (hi.toNat % 2 ^ k) * 2 ^ m := by
  have hpq : 2 ^ k * 2 ^ m = 2 ^ 64 := by rw [← Nat.pow_add, hkm]
  have hlt : lo.toNat / 2 ^ k < 2 ^ m :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [Nat.mul_comm, hpq]; exact lo.isLt)
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, ← hpq, Nat.mul_mod_mul_right,
    Nat.mul_comm (hi.toNat % 2 ^ k), Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hlt, Nat.add_comm]

def ctzClamped (w : UInt64) : BitVec 64 :=
  (w.toBitVec.reverse ||| 1#64).clz

theorem ctzClamped_spec (w : UInt64) :
    let k := (ctzClamped w).toNat
    k ≤ 63 ∧ w.toNat % 2 ^ k = 0 ∧ (w.toBitVec.getLsbD k = true ∨ k = 63) := by
  have hbit (i : Nat) :
      (w.toBitVec.reverse ||| 1#64).reverse.getLsbD i =
        (w.toBitVec.getLsbD i || decide (i = 63)) := by
    simp only [BitVec.getLsbD_reverse, BitVec.getMsbD_or, BitVec.getMsbD_reverse]
    simp only [BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_one]
    grind
  have hne : (w.toBitVec.reverse ||| 1#64).reverse ≠ 0#64 := fun h => by
    simpa [h] using hbit 63
  dsimp only [ctzClamped]
  rw [BitVec.clz_eq_reverse_ctz]
  refine ⟨Nat.lt_succ_iff.mp (BitVec.lt_def.mp (BitVec.ctz_lt_iff_ne_zero.mpr hne)), ?_,
    by simpa [hbit] using BitVec.getLsbD_true_ctz_of_ne_zero hne⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hi : i < (w.toBitVec.reverse ||| 1#64).reverse.ctz.toNat
  · have hf := BitVec.getLsbD_false_of_lt_ctz hi
    rw [hbit i, Bool.or_eq_false_iff] at hf
    simpa [hi, BitVec.getLsbD] using hf.1
  · simp [hi]

def shiftWord (lo hi : UInt64) (k : BitVec 64) : UInt64 :=
  .ofBitVec ((lo.toBitVec >>> (k.toNat % 64)) ||| (hi.toBitVec <<< ((0#64 - k).toNat % 64)))

theorem shift256_spec (b0 b1 b2 b3 : UInt64) (hnz : ctzClamped b0 ≠ 0#64) :
    let k := ctzClamped b0
    let r := val256 (shiftWord b0 b1 k) (shiftWord b1 b2 k) (shiftWord b2 b3 k)
      (.ofBitVec (b3.toBitVec >>> (k.toNat % 64)))
    (2 : Int) ^ k.toNat * r = val256 b0 b1 b2 b3 ∧ (r % 2 = 0 → k.toNat = 63) := by
  dsimp only
  obtain ⟨hk63, hmod0, hlsb⟩ := ctzClamped_spec b0
  generalize hk : ctzClamped b0 = k at hnz hk63 hmod0 hlsb ⊢
  have hk1 : 0 < k.toNat := BitVec.toNat_pos_of_ne_zero hnz
  have hkm : k.toNat % 64 = k.toNat := Nat.mod_eq_of_lt (by omega)
  have hnm : (0#64 - k).toNat % 64 = 64 - k.toNat := by grind
  have hpq : 2 ^ k.toNat * 2 ^ (64 - k.toNat) = 2 ^ 64 := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hlimb (lo hi : UInt64) :
      2 ^ k.toNat * (shiftWord lo hi k).toNat + lo.toNat % 2 ^ k.toNat =
        lo.toNat + 2 ^ 64 * (hi.toNat % 2 ^ k.toNat) := by
    dsimp only [shiftWord]
    rw [UInt64.toNat_ofBitVec, hkm, hnm, toNat_funnel lo.toBitVec hi.toBitVec (by omega),
      UInt64.toNat_toBitVec, UInt64.toNat_toBitVec]
    have := Nat.div_add_mod lo.toNat (2 ^ k.toNat)
    grind
  have h0 := hlimb b0 b1
  have h1 := hlimb b1 b2
  have h2 := hlimb b2 b3
  have h3 : 2 ^ k.toNat * (UInt64.ofBitVec (b3.toBitVec >>> (k.toNat % 64))).toNat +
      b3.toNat % 2 ^ k.toNat = b3.toNat := by
    simpa [shiftWord] using hlimb b3 0
  refine ⟨?_, fun heven => hlsb.resolve_left fun ht => ?_⟩
  · have hpow : (2 : Int) ^ k.toNat = ((2 ^ k.toNat : Nat) : Int) := by simp
    dsimp only [val256]
    rw [hpow]
    rw [hmod0] at h0
    grind
  · have hbit : (shiftWord b0 b1 k).toBitVec.getLsbD 0 = true := by simp [shiftWord, hkm, ht]
    have := (getLsbD_zero_iff _).mp hbit
    dsimp only [val256] at heven
    omega

def extr1 (hi lo : UInt64) : UInt64 :=
  .ofBitVec ((hi.toBitVec <<< 63) ||| (lo.toBitVec >>> 1))

theorem shift1_val320 (x0 x1 x2 x3 x4 : UInt64) (heven : val320 x0 x1 x2 x3 x4 % 2 = 0) :
    2 * val320 (extr1 x1 x0) (extr1 x2 x1) (extr1 x3 x2) (extr1 x4 x3)
      (.ofBitVec (x4.toBitVec >>> 1)) = val320 x0 x1 x2 x3 x4 := by
  have he (hi lo : UInt64) : (extr1 hi lo).toNat = lo.toNat / 2 + (hi.toNat % 2) * 2 ^ 63 := by
    dsimp only [extr1]
    rw [UInt64.toNat_ofBitVec, BitVec.or_comm, toNat_funnel lo.toBitVec hi.toBitVec rfl,
      UInt64.toNat_toBitVec, UInt64.toNat_toBitVec]
  have h0 := he x1 x0
  have h1 := he x2 x1
  have h2 := he x3 x2
  have h3 := he x4 x3
  have h4 : (UInt64.ofBitVec (x4.toBitVec >>> 1)).toNat = x4.toNat / 2 := by
    simpa [extr1] using he 0 x4
  dsimp only [val320, val256] at heven ⊢
  omega

abbrev sub0Carry (b a : UInt64) : Bool :=
  ((b.toBitVec - a.toBitVec).toNat : Int) == (b.toNat : Int) - (a.toNat : Int)

abbrev sbcCarry (b a : UInt64) (c : Bool) : Bool :=
  decide ((a.toNat : Int) + (if c then 0 else 1) ≤ (b.toNat : Int))

abbrev sbcWord (b a : UInt64) (c : Bool) : UInt64 :=
  .ofBitVec (b.toBitVec - a.toBitVec - BitVec.ofNat 64 (!c).toNat)

abbrev add0Carry (x y : UInt64) : Bool :=
  ((x.toBitVec + y.toBitVec).toNat : Int) != (x.toNat : Int) + (y.toNat : Int)

abbrev adcCarry (x y : UInt64) (c : Bool) : Bool :=
  ((x.toBitVec + y.toBitVec + BitVec.ofNat 64 c.toNat).toNat : Int) !=
    (x.toNat : Int) + (y.toNat : Int) + (if c then 1 else 0)

abbrev adcWord (x y : UInt64) (c : Bool) : UInt64 :=
  .ofBitVec (x.toBitVec + y.toBitVec + BitVec.ofNat 64 c.toNat)

theorem sbc_step (b a : UInt64) (c : Bool) :
    ((sbcWord b a c).toNat : Int) - (if sbcCarry b a c then 0 else 1) * 2 ^ 64 =
      (b.toNat : Int) - (a.toNat : Int) - (if c then 0 else 1) := by
  dsimp only [sbcWord, sbcCarry]
  cases c <;> grind

theorem adc_step (x y : UInt64) (c : Bool) :
    ((adcWord x y c).toNat : Int) + (if adcCarry x y c then 1 else 0) * 2 ^ 64 =
      (x.toNat : Int) + (y.toNat : Int) + (if c then 1 else 0) := by
  dsimp only [adcWord, adcCarry]
  cases c <;> grind

theorem sub320_spec (b0 b1 b2 b3 b4 a0 a1 a2 a3 a4 : UInt64) :
    let c0 := sub0Carry b0 a0
    let c1 := sbcCarry b1 a1 c0
    let c2 := sbcCarry b2 a2 c1
    let c3 := sbcCarry b3 a3 c2
    let c4 := sbcCarry b4 a4 c3
    let r := val320 (.ofBitVec (b0.toBitVec - a0.toBitVec))
      (sbcWord b1 a1 c0) (sbcWord b2 a2 c1) (sbcWord b3 a3 c2) (sbcWord b4 a4 c3)
    (c4 = true ↔ val320 a0 a1 a2 a3 a4 ≤ val320 b0 b1 b2 b3 b4) ∧
      (val320 a0 a1 a2 a3 a4 ≤ val320 b0 b1 b2 b3 b4 →
        r = val320 b0 b1 b2 b3 b4 - val320 a0 a1 a2 a3 a4) := by
  intro c0 c1 c2 c3 c4 r
  have h0 : ((UInt64.ofBitVec (b0.toBitVec - a0.toBitVec)).toNat : Int) -
      (if c0 then 0 else 1) * 2 ^ 64 = (b0.toNat : Int) - (a0.toNat : Int) := by
    dsimp only [c0, sub0Carry]; grind
  have h1 := sbc_step b1 a1 c0
  have h2 := sbc_step b2 a2 c1
  have h3 := sbc_step b3 a3 c2
  have h4 := sbc_step b4 a4 c3
  have hlt := val256_lt (.ofBitVec (b0.toBitVec - a0.toBitVec))
    (sbcWord b1 a1 c0) (sbcWord b2 a2 c1) (sbcWord b3 a3 c2)
  have h4lt : (sbcWord b4 a4 c3).toNat < 2 ^ 64 := (sbcWord b4 a4 c3).toNat_lt
  dsimp only [r, c1, c2, c3, c4, val320, val256] at h1 h2 h3 h4 hlt h4lt ⊢
  split at h4
  · next hc => exact ⟨⟨fun _ => by omega, fun _ => hc⟩, fun _ => by omega⟩
  · next hc => exact ⟨⟨fun h => absurd h hc, fun _ => by omega⟩, fun _ => by omega⟩

theorem sub256_spec (b0 b1 b2 b3 a0 a1 a2 a3 : UInt64) :
    let c0 := sub0Carry b0 a0
    let c1 := sbcCarry b1 a1 c0
    let c2 := sbcCarry b2 a2 c1
    let c3 := sbcCarry b3 a3 c2
    let r := val256 (.ofBitVec (b0.toBitVec - a0.toBitVec))
      (sbcWord b1 a1 c0) (sbcWord b2 a2 c1) (sbcWord b3 a3 c2)
    (c3 = true ↔ val256 a0 a1 a2 a3 ≤ val256 b0 b1 b2 b3) ∧
      (val256 a0 a1 a2 a3 ≤ val256 b0 b1 b2 b3 → r = val256 b0 b1 b2 b3 - val256 a0 a1 a2 a3) := by
  obtain ⟨hc, hr⟩ := sub320_spec b0 b1 b2 b3 0 a0 a1 a2 a3 0
  simp only [val320, UInt64.toNat_zero, Int.natCast_zero, Int.mul_zero, Int.add_zero] at hc hr
  have hc' : ∀ c : Bool, sbcCarry 0 0 c = c := fun c => by cases c <;> decide
  rw [hc'] at hc
  exact ⟨hc, fun h => by simpa [sbcWord, hc.mpr h] using hr h⟩

theorem add320_val_of_lt (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : UInt64)
    (h : val320 x0 x1 x2 x3 x4 + val320 y0 y1 y2 y3 y4 < 2 ^ 320) :
    let c0 := add0Carry x0 y0
    let c1 := adcCarry x1 y1 c0
    let c2 := adcCarry x2 y2 c1
    let c3 := adcCarry x3 y3 c2
    val320 (.ofBitVec (x0.toBitVec + y0.toBitVec))
      (adcWord x1 y1 c0) (adcWord x2 y2 c1) (adcWord x3 y3 c2) (adcWord x4 y4 c3) =
      val320 x0 x1 x2 x3 x4 + val320 y0 y1 y2 y3 y4 := by
  intro c0 c1 c2 c3
  have h0 : ((UInt64.ofBitVec (x0.toBitVec + y0.toBitVec)).toNat : Int) +
      (if c0 then 1 else 0) * 2 ^ 64 = (x0.toNat : Int) + (y0.toNat : Int) := by
    dsimp only [c0, add0Carry]; grind
  have h1 := adc_step x1 y1 c0
  have h2 := adc_step x2 y2 c1
  have h3 := adc_step x3 y3 c2
  have h4 := adc_step x4 y4 c3
  dsimp only [c1, c2, c3, val320, val256] at h h1 h2 h3 h4 ⊢
  omega

theorem odd_of_dvd_odd {c g : Int} (hg : g % 2 = 1) (h : c ∣ g) : c % 2 = 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [Int.mul_emod] at hg
  rcases Int.emod_two_eq c with h0 | h1 <;> simp_all

theorem odd_dvd_of_dvd_two_pow_mul {c : Int} (hc : c % 2 = 1) (k : Nat) {m : Int}
    (h : c ∣ (2 : Int) ^ k * m) : c ∣ m := by
  induction k generalizing m with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih (by rwa [Int.pow_succ, Int.mul_assoc] at h)
    have h2 : (c + 1) / 2 * 2 = c + 1 := by omega
    exact ⟨(c + 1) / 2 * q - m, by grind⟩

theorem gcd_of_two_pow_mul_odd {A B B' : Int} (k : Nat) (h : (2 : Int) ^ k * B' = B)
    (hodd : (Int.gcd A B : Int) % 2 = 1) : Int.gcd A B' = Int.gcd A B := by
  rw [Int.gcd_right_eq_iff]
  intro c hcA
  exact ⟨fun hcB' => h ▸ Int.dvd_mul_of_dvd_right hcB',
    fun hcB => odd_dvd_of_dvd_two_pow_mul (odd_of_dvd_odd hodd (Int.dvd_coe_gcd hcA hcB)) k
      (h ▸ hcB)⟩

theorem shift_mod_inv {k : Nat} {a u u' v v' n : Int}
    (hn_odd : n % 2 = 1) (hu : (2 : Int) ^ k * u' = u)
    (hv : ((2 : Int) ^ k * v') % n = v % n) (hinv : (a * v - u) % n = 0) :
    (a * v' - u') % n = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero]
  apply odd_dvd_of_dvd_two_pow_mul hn_odd k
  rw [Int.dvd_iff_emod_eq_zero,
    show (2 : Int) ^ k * (a * v' - u') = a * ((2 : Int) ^ k * v') - u by rw [← hu]; grind,
    Int.sub_emod, Int.mul_emod a, hv, ← Int.mul_emod, ← Int.sub_emod, hinv]

public theorem mod_inv_of_beeu_end {a y out n : Int}
    (h_n_pos : 0 < n) (h_inv : (a * y + 1) % n = 0) (h_out : out = n - y % n) :
    0 < out ∧ out ≤ n ∧ (a * out) % n = 1 % n := by
  have := Int.emod_nonneg y (Int.ne_of_gt h_n_pos)
  have := Int.emod_lt_of_pos y h_n_pos
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h_inv
  have hy := Int.mul_ediv_add_emod y n
  exact ⟨by omega, by omega, by
    rw [show a * out = 1 + n * (a - q + a * (y / n)) by grind, Int.add_mul_emod_self_left]⟩

theorem le_255_of_two_pow_mul_le {σ : Nat} {u N : Int}
    (hu : 0 < u) (h : (2 : Int) ^ σ * u ≤ N) (hN : N < 2 ^ 256) : σ ≤ 255 := by
  apply Nat.le_of_not_lt
  intro hgt
  have h1 : (2 : Int) ^ σ ≤ (2 : Int) ^ σ * u := by
    simpa using Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ u by omega)
      (Int.pow_nonneg (by decide))
  have h2 : (2 : Int) ^ 256 ≤ (2 : Int) ^ σ := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (show 256 ≤ σ by omega)
  omega

theorem BeeuInv.bounds {a N : Int} {σ τ : Nat} {B A X Y : Int}
    (h : BeeuInv a N σ τ B A X Y) (hB : 0 < B) (hN_pos : 0 < N) (hN_lt : N < 2 ^ 256) :
    X < 2 ^ 319 ∧ Y < 2 ^ 319 ∧ (σ + τ + 2 : Int) ≤ 512 := by
  have hσ := le_255_of_two_pow_mul_le hB h.B_shifted hN_lt
  have hτ := le_255_of_two_pow_mul_le h.A_pos h.A_shifted hN_lt
  have hM : (σ + τ + 2 : Int) ≤ 512 := by omega
  have := Int.mul_le_mul_of_nonneg_left hM (Int.le_of_lt hN_pos)
  have := h.X_lt
  have := h.Y_lt
  exact ⟨by omega, by omega, hM⟩

theorem shift_phase_bound {X X₁ N M B : Int} {k : Nat}
    (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hX : X < 2 * (N * M)) (hX_odd : B % 2 = 1 → X < N * M)
    (hk : B % 2 = 0 → 1 ≤ k) (h : (2 : Int) ^ k * X₁ ≤ X + ((2 : Int) ^ k - 1) * N) :
    X₁ < N * (M + k) := by
  cases k with
  | zero =>
    simp only [Int.pow_zero, Int.one_mul, Int.sub_self, Int.zero_mul, Int.add_zero,
      Int.natCast_zero] at h ⊢
    have := hX_odd (by omega)
    omega
  | succ k =>
    have hp : (2 : Int) ≤ 2 ^ (k + 1) := by
      have : (1 : Int) ≤ 2 ^ k := Int.pow_pos (by decide)
      rw [Int.pow_succ]
      omega
    have h1 : X₁ < N * (M + 1) := Int.not_le.mp fun hge => by
      have := Int.mul_le_mul_of_nonneg_left hge (show (0 : Int) ≤ 2 ^ (k + 1) by omega)
      have := Int.mul_le_mul_of_nonneg_right hp (Int.mul_nonneg hN hM)
      grind
    have := Int.mul_le_mul_of_nonneg_left (show M + 1 ≤ M + (k + 1 : Nat) by omega) hN
    omega

theorem pos_and_le_of_two_pow_mul {k : Nat} {u u' : Int}
    (hu : 0 < u) (h : (2 : Int) ^ k * u' = u) : 0 < u' ∧ u' ≤ u := by
  have hp : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  have hu' : 0 < u' := Int.pos_of_mul_pos_right (h ▸ hu) hp
  have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ 2 ^ k by omega) (Int.le_of_lt hu')
  exact ⟨hu', by omega⟩

theorem BeeuInv.step {a N B A X Y B₁ A₁ X₁ Y₁ B' A' X' Y' : Int} {σ τ k₁ k₂ : Nat}
    (hI : BeeuInv a N σ τ B A X Y) (hN_pos : 0 < N) (hN_odd : N % 2 = 1)
    (hM_le : (σ + τ + 2 : Int) ≤ 512) (hB_pos : 0 < B)
    (hs1 : ShiftRel N B X B₁ X₁ k₁) (hs2 : ShiftRel N A Y A₁ Y₁ k₂)
    (hupd : if A₁ ≤ B₁ then B' = B₁ - A₁ ∧ A' = A₁ ∧ X' = X₁ + Y₁ ∧ Y' = Y₁
      else B' = B₁ ∧ A' = A₁ - B₁ ∧ X' = X₁ ∧ Y' = Y₁ + X₁) :
    (B' + A').toNat < (B + A).toNat ∧ BeeuInv a N (σ + k₁) (τ + k₂) B' A' X' Y' := by
  have hN0 : 0 ≤ N := Int.le_of_lt hN_pos
  let M : Int := σ + τ + 2
  let M' : Int := ((σ + k₁ : Nat) : Int) + ((τ + k₂ : Nat) : Int) + 2
  obtain ⟨hB₁_pos, hB₁_le⟩ := pos_and_le_of_two_pow_mul hB_pos hs1.u_eq
  obtain ⟨hA₁_pos, hA₁_le⟩ := pos_and_le_of_two_pow_mul hI.A_pos hs2.u_eq
  have hX₁_inv := shift_mod_inv hN_odd hs1.u_eq hs1.v_mod hI.X_inv
  have hY₁_inv : (a * Y₁ + A₁) % N = 0 := by
    simpa [Int.sub_neg] using shift_mod_inv (u := -A) (u' := -A₁) hN_odd
      (by have := hs2.u_eq; grind) hs2.v_mod (by simpa [Int.sub_neg] using hI.Y_inv)
  have hX₁ := shift_phase_bound hN0 (by omega) hI.X_lt hI.X_lt_odd hs1.even_in hs1.v_le
  have hY₁ := shift_phase_bound hN0 (by omega) hI.Y_lt hI.Y_lt_odd hs2.even_in hs2.v_le
  have hX₁_M' : X₁ < N * M' :=
    Int.lt_of_lt_of_le hX₁ (Int.mul_le_mul_of_nonneg_left (by omega) hN0)
  have hY₁_M' : Y₁ < N * M' :=
    Int.lt_of_lt_of_le hY₁ (Int.mul_le_mul_of_nonneg_left (by omega) hN0)
  have hNM'0 : 0 ≤ N * M' := Int.mul_nonneg hN0 (by omega)
  have hsum_clamp (hodd : (B₁ - A₁) % 2 = 1) : X₁ + Y₁ < N * M' := by
    have hNM : N * M ≤ N * 512 := Int.mul_le_mul_of_nonneg_left hM_le hN0
    have h63 {v v₁ w₁ : Int} {k : Nat} (hv : v < 2 * (N * M))
        (hle : (2 : Int) ^ 63 * v₁ ≤ v + ((2 : Int) ^ 63 - 1) * N)
        (hw : w₁ < N * (M + k)) (hk : 2 + (M + k) ≤ M') : v₁ + w₁ < N * M' := by
      have hv2 : v₁ < N * 2 := by omega
      have := Int.mul_le_mul_of_nonneg_left hk hN0
      grind
    by_cases h : B₁ % 2 = 0
    · have hk1 := hs1.even_out h
      exact h63 hI.X_lt (hk1 ▸ hs1.v_le) hY₁ (by omega)
    · have hk2 := hs2.even_out (by omega)
      rw [Int.add_comm]
      exact h63 hI.Y_lt (hk2 ▸ hs2.v_le) hX₁ (by omega)
  have hg_odd : (Int.gcd A B : Int) % 2 = 1 :=
    hI.gcd_eq ▸ odd_of_dvd_odd hN_odd (Int.gcd_dvd_right a N)
  have hg1 := gcd_of_two_pow_mul_odd k₁ hs1.u_eq hg_odd
  have hg2 : Int.gcd A₁ B₁ = Int.gcd a N := by
    rw [Int.gcd_comm, gcd_of_two_pow_mul_odd k₂ hs2.u_eq (by rwa [Int.gcd_comm, hg1]),
      Int.gcd_comm, hg1, hI.gcd_eq]
  have hshift {s k : Nat} {u u₁ u' : Int} (hsu : (2 : Int) ^ s * u ≤ N)
      (heq : (2 : Int) ^ k * u₁ = u) (hle : u' ≤ u₁) : (2 : Int) ^ (s + k) * u' ≤ N := by
    have h1 := Int.mul_le_mul_of_nonneg_left hle (Int.pow_nonneg (n := 2) (m := s + k) (by decide))
    rw [Int.pow_add, Int.mul_assoc, Int.mul_assoc, heq] at h1
    rw [Int.pow_add, Int.mul_assoc]
    omega
  have hadd_mod : (a * (X₁ + Y₁) + (A₁ - B₁)) % N = 0 := by
    rw [show a * (X₁ + Y₁) + (A₁ - B₁) = (a * X₁ - B₁) + (a * Y₁ + A₁) by grind,
      Int.add_emod, hX₁_inv, hY₁_inv]
    simp
  dsimp only [M'] at hX₁_M' hY₁_M' hNM'0 hsum_clamp
  split at hupd <;> rcases hupd with ⟨hB', hA', hX', hY'⟩ <;> subst B' A' X' Y'
  · exact ⟨by omega, by rwa [Int.gcd_sub_self_right], by omega, hA₁_pos,
      by rwa [show a * (X₁ + Y₁) - (B₁ - A₁) = a * (X₁ + Y₁) + (A₁ - B₁) by omega], hY₁_inv,
      hshift hI.B_shifted hs1.u_eq (by omega), hshift hI.A_shifted hs2.u_eq (Int.le_refl _),
      by omega, hsum_clamp, by omega, fun _ => hY₁_M'⟩
  · exact ⟨by omega, by rwa [Int.gcd_sub_self_left], by omega, by omega, hX₁_inv,
      by rwa [Int.add_comm Y₁ X₁],
      hshift hI.B_shifted hs1.u_eq (Int.le_refl _), hshift hI.A_shifted hs2.u_eq (by omega),
      by omega, fun _ => hX₁_M', by omega, fun h => by have := hsum_clamp (by omega); omega⟩

theorem PairAt.to_owned {w1 w2 : UInt64} {a : BitVec 64} (m : DataMem)
    (h : PairAt w1 w2 a m) : Owned 16 a m := by
  rw [show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 a (by decide)]
  exact sep_mono (fun _ hx => ⟨w1.toBytes, w1.toBytes_length, hx⟩)
    (fun _ hx => ⟨w2.toBytes, w2.toBytes_length, hx⟩) h

theorem owned112_eq (a : BitVec 64) :
    Owned 112 a =
      Owned 16 a ⋆ Owned 16 (a + 16#64) ⋆ Owned 16 (a + 32#64) ⋆ Owned 16 (a + 48#64) ⋆
      Owned 16 (a + 64#64) ⋆ Owned 16 (a + 80#64) ⋆ Owned 16 (a + 96#64) := by
  rw [← Owned.split 16 16 a (by decide), ← Owned.split 32 16 a (by decide),
    ← Owned.split 48 16 a (by decide), ← Owned.split 64 16 a (by decide),
    ← Owned.split 80 16 a (by decide), ← Owned.split 96 16 a (by decide)]

public theorem stackFrame_to_reserve {r₀ : Reg64s} {sp : BitVec 64} {R : DataMem → Prop}
    {m : DataMem} (h : m =⋆ StackFrame r₀ (sp - 112#64) ⋆ R) :
    m =⋆ Reserve 112 sp ⋆ R := by
  rw [Reserve, show BitVec.ofNat 64 112 = 112#64 from rfl, owned112_eq]
  refine sep_mono ?_ (fun _ hx => hx) h
  dsimp only [StackFrame]
  repeat first | exact PairAt.to_owned | refine fun _ => sep_mono ?_ PairAt.to_owned

theorem pairs_to_bytes32 (w0 w1 w2 w3 : UInt64) (p : BitVec 64) :
    let bs := (w0.toBytes ++ w1.toBytes) ++ (w2.toBytes ++ w3.toBytes)
    bs.length = 32 ∧ Int.ofBytes bs = val256 w0 w1 w2 w3 ∧
      (PairAt w0 w1 p ⋆ PairAt w2 w3 (p + 16#64)) = Eq (bs.At p) := by
  refine ⟨by simp [UInt64.toBytes_length], ?_, ?_⟩
  · simp only [Int.ofBytes_append, List.length_append, UInt64.toBytes, Int.toBytes_length,
      ofBytes_toBytes, Int.take, show 8 * 8 = 64 from rfl, BitVec.toInt_emod_two_pow,
      UInt64.toNat_toBitVec, val256]
    omega
  · simp [Mem.At_append_sep, UInt64.toBytes_length, PairAt, UInt64.At, -List.append_assoc]

theorem bytes32_to_pairs (bs : List UInt8) (p : BitVec 64) (h : bs.length = 32) :
    let w0 := UInt64.ofBytes bs
    let w1 := UInt64.ofBytes (bs.drop 8)
    let w2 := UInt64.ofBytes (bs.drop 16)
    let w3 := UInt64.ofBytes (bs.drop 24)
    Eq (bs.At p) = (PairAt w0 w1 p ⋆ PairAt w2 w3 (p + 16#64)) ∧
      val256 w0 w1 w2 w3 = Int.ofBytes bs := by
  have hsplit : bs = ((UInt64.ofBytes bs).toBytes ++ (UInt64.ofBytes (bs.drop 8)).toBytes) ++
      ((UInt64.ofBytes (bs.drop 16)).toBytes ++ (UInt64.ofBytes (bs.drop 24)).toBytes) := by
    simp only [UInt64.toBytes_ofBytes, List.length_drop, h, Nat.reduceLeDiff, Nat.reduceSubDiff]
    ext i
    grind
  obtain ⟨_, hval, heq⟩ := pairs_to_bytes32 (UInt64.ofBytes bs) (UInt64.ofBytes (bs.drop 8))
    (UInt64.ofBytes (bs.drop 16)) (UInt64.ofBytes (bs.drop 24)) p
  exact ⟨(congrArg (fun l => Eq (l.At p)) hsplit).trans heq.symm,
    hval.symm.trans (congrArg Int.ofBytes hsplit.symm)⟩

theorem checkSPAlignment_ok (base : RegOrSp .W64) (off : AddrOff) (s : MachineData)
    (ok : Unit → Effects) (h_align : base = .SP → s.regs.SP.toBitVec % 16#64 = 0#64) :
    AddrExpr.checkSPAlignment ⟨base, off⟩ s ok = ok () := by
  rcases base with ⟨_ | _, _⟩
  · rfl
  · simp [AddrExpr.checkSPAlignment, Reg64s.getRegOrSp, RegOrSp.base, Reg64s.getRegOrSp64,
      BitVec.take, h_align rfl]

theorem step_stp64 [PACFunction] [SymbolResolver] {p : Program} [WellFormedLayout p]
    {k : Nat} {r1 r2 : XReg} {base : RegOrSp .W64} {off : Int64} {idx : Option Index}
    {regs : Reg64s} {status : StatusFlags} {tpidrEL0 : UInt64} {pauth : Option PAuth} {dmem : DataMem}
    {R : DataMem → Prop} {post : MachineState → Prop}
    (addr : BitVec 64)
    (h_dir : p[k]? = some (.instr ⟨.W64, .STP r1 r2 ⟨base, .imm ⟨.int64 off, idx⟩⟩⟩))
    (h_idx : idx ≠ some .Post)
    (h_align : base = .SP → regs.SP.toBitVec % 16#64 = 0#64)
    (h_addr : regs.getRegOrSp64 base.base + BitVec.ofInt 64 off.toInt = addr)
    (h_mem : dmem =⋆ Owned 16 addr ⋆ R)
    (h_cont : ∀ dmem',
      (dmem' =⋆ PairAt (regs.getXReg r1) (regs.getXReg r2) addr ⋆ R) →
      Eventually (step1 p.toExecutable) post
        ⟨⟨match idx with | some _ => regs.setRegOrSp base addr | none => regs, status, tpidrEL0, pauth, dmem'⟩,
          p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨⟨regs, status, tpidrEL0, pauth, dmem⟩, p.toExecutable.addrOf k⟩ := by
  refine step_at h_dir ?_
  rw [show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 addr (by decide), sep_assoc] at h_mem
  obtain ⟨bs1, hl1, h_mem⟩ := Owned.elim h_mem
  rw [sep_comm_l] at h_mem
  obtain ⟨bs2, hl2, h_mem⟩ := Owned.elim h_mem
  rw [sep_comm_l] at h_mem
  have h2 := Mem.storeInt_sep addr 8 bs1 _ dmem ⟨h_mem, hl1⟩ (regs.getXReg r1).toBitVec.toInt
  rw [sep_comm_l] at h2
  have hst2 := Mem.storeInt_sep (addr + 8#64) 8 bs2 _ _ ⟨h2, hl2⟩ (regs.getXReg r2).toBitVec.toInt
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All]
  rw [checkSPAlignment_ok base _ ⟨regs, status, tpidrEL0, pauth, dmem⟩ _ h_align]
  rcases idx with _ | (_ | _)
  case some.Post => exact (h_idx rfl).elim
  all_goals
    simp only [AddrExpr.eval, ConstExpr.interp!, Reg64s.getRegOrSp, Reg64s.getRegOrZr,
      RegOrZr.base, Reg64s.getRegOrZr64, BitVec.take, BitVec.extractLsb'_eq_self, BitVec.signed,
      BitVec.ofInt_add, BitVec.ofInt_toInt, h_addr]
    rw [store_sep _ addr .W64 _ _ bs1 _ h_mem hl1, Kraken.Effects.All_require_write_access]
    dsimp only [MemWidth.bytes]
    rw [store_sep _ (addr + 8#64) .W64 _ _ bs2 _ h2 hl2, Kraken.Effects.All_require_write_access]
    exact h_cont _ (by dsimp only [PairAt, UInt64.At, UInt64.toBytes]; rwa [sep_assoc, sep_comm_l])

theorem step_ldp64 [PACFunction] [SymbolResolver] {p : Program} [WellFormedLayout p]
    {k : Nat} {r1 r2 : XReg} {base : RegOrSp .W64} {off : Int64} {idx : Option Index}
    {regs : Reg64s} {status : StatusFlags} {tpidrEL0 : UInt64} {pauth : Option PAuth} {dmem : DataMem}
    {w1 w2 : UInt64} {R : DataMem → Prop} {post : MachineState → Prop}
    (addr : BitVec 64)
    (h_dir : p[k]? = some (.instr ⟨.W64, .LDP r1 r2 ⟨base, .imm ⟨.int64 off, idx⟩⟩⟩))
    (h_idx : idx ≠ some .Pre)
    (h_align : base = .SP → regs.SP.toBitVec % 16#64 = 0#64)
    (h_addr : (match idx with
        | some .Post => regs.getRegOrSp64 base.base
        | _ => regs.getRegOrSp64 base.base + BitVec.ofInt 64 off.toInt) = addr)
    (h_mem : dmem =⋆ PairAt w1 w2 addr ⋆ R)
    (h_cont :
      let regs' := match idx with
        | some _ => regs.setRegOrSp base (addr + BitVec.ofInt 64 off.toInt)
        | none => regs
      Eventually (step1 p.toExecutable) post
        ⟨⟨(regs'.setXReg r1 w1.toBitVec).setXReg r2 w2.toBitVec, status, tpidrEL0, pauth, dmem⟩,
          p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨⟨regs, status, tpidrEL0, pauth, dmem⟩, p.toExecutable.addrOf k⟩ := by
  refine step_at h_dir ?_
  dsimp only [PairAt, UInt64.At] at h_mem
  rw [sep_assoc] at h_mem
  have h2 := h_mem
  rw [sep_comm_l] at h2
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All]
  rw [checkSPAlignment_ok base _ ⟨regs, status, tpidrEL0, pauth, dmem⟩ _ h_align]
  rcases idx with _ | (_ | _)
  case some.Pre => exact (h_idx rfl).elim
  all_goals
    simp only [AddrExpr.eval, ConstExpr.interp!, Reg64s.getRegOrSp, BitVec.take,
      BitVec.extractLsb'_eq_self, BitVec.signed, BitVec.ofInt_add, BitVec.ofInt_toInt, h_addr]
    rw [load_sep _ addr .W64 _ w1.toBytes _ h_mem w1.toBytes_length,
      Kraken.Effects.All_require_read_access,
      load_sep _ (addr + 8#64) .W64 _ w2.toBytes _ h2 w2.toBytes_length,
      Kraken.Effects.All_require_read_access]
    simpa [MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64,
      UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Kraken.Effects.All] using h_cont

public theorem prologue_correct [PACFunction] [SymbolResolver] [WellFormedLayout prologue]
    (a_bs n_bs : List UInt8) (R : DataMem → Prop)
    (h_a_len : a_bs.length = 32) (h_n_len : n_bs.length = 32) :
    FragmentSpec prologue
      (fun s => s.regs.SP.toBitVec % 16#64 = 0#64 ∧
        (s.dmem =⋆ Reserve 112 s.regs.SP.toBitVec ⋆
          (Eq (a_bs.At s.regs.X1.toBitVec) ⋆ Eq (n_bs.At s.regs.X2.toBitVec) ⋆ R)))
      (fun s s' =>
        let sp' := s.regs.SP.toBitVec - 112#64
        s'.regs.SP.toBitVec = sp' ∧ s'.regs.X29.toBitVec = sp' ∧
        beeuB s'.regs = Int.ofBytes a_bs ∧ beeuA s'.regs = Int.ofBytes n_bs ∧
        beeuN s'.regs = Int.ofBytes n_bs ∧ beeuX s'.regs = 1 ∧ beeuY s'.regs = 0 ∧
        (s'.dmem =⋆ StackFrame s.regs sp' ⋆
          (Eq (a_bs.At s.regs.X1.toBitVec) ⋆ Eq (n_bs.At s.regs.X2.toBitVec) ⋆ R))) := by
  rintro ⟨r₀, status, tpidrEL0, pauth, dmem⟩ ⟨hal, hm⟩
  dsimp only at hal hm ⊢
  rw [start_eq_addrOf_zero prologue]
  rw [Reserve, show BitVec.ofNat 64 112 = 112#64 from rfl] at hm
  generalize hsp' : r₀.SP.toBitVec - 112#64 = sp' at hm ⊢
  have hal' : sp' % 16#64 = 0#64 := by grind
  rw [owned112_eq] at hm
  refine step_stp64 sp' rfl nofun (fun _ => hal)
    (by simp only [RegOrSp.base, Reg64s.getRegOrSp64, BitVec.ofInt_int64ToInt, ← hsp']; grind)
    (by ecancel) fun dmem hm => ?_
  dsimp only [Reg64s.setRegOrSp, Reg64s.setRegOrSp64, Reg64s.getXReg] at hm ⊢
  sym => kstep 1; tactic =>
  refine step_stp64 (sp' + 16#64) rfl nofun (fun _ => hal') rfl (by ecancel) fun dmem hm => ?_
  refine step_stp64 (sp' + 32#64) rfl nofun (fun _ => hal') rfl (by ecancel) fun dmem hm => ?_
  refine step_stp64 (sp' + 48#64) rfl nofun (fun _ => hal') rfl (by ecancel) fun dmem hm => ?_
  refine step_stp64 (sp' + 64#64) rfl nofun (fun _ => hal') rfl (by ecancel) fun dmem hm => ?_
  refine step_stp64 (sp' + 80#64) rfl nofun (fun _ => hal') rfl (by ecancel) fun dmem hm => ?_
  refine step_stp64 (sp' + 96#64) rfl nofun (fun _ => hal') rfl (by ecancel) fun dmem hm => ?_
  dsimp only [Reg64s.getXReg] at hm
  have hsf : dmem =⋆ StackFrame r₀ sp' ⋆
      (Eq (a_bs.At r₀.X1.toBitVec) ⋆ Eq (n_bs.At r₀.X2.toBitVec) ⋆ R) := by
    dsimp only [StackFrame]
    ecancel
  obtain ⟨ha_eq, ha_val⟩ := bytes32_to_pairs a_bs r₀.X1.toBitVec h_a_len
  obtain ⟨hn_eq, hn_val⟩ := bytes32_to_pairs n_bs r₀.X2.toBitVec h_n_len
  rw [ha_eq, hn_eq] at hm
  refine step_ldp64 r₀.X1.toBitVec rfl nofun nofun (BitVec.add_zero _) (by ecancel) ?_
  dsimp only [Reg64s.setXReg]
  refine step_ldp64 (r₀.X1.toBitVec + 16#64) rfl nofun nofun rfl (by ecancel) ?_
  dsimp only [Reg64s.setXReg]
  refine step_ldp64 r₀.X2.toBitVec rfl nofun nofun (BitVec.add_zero _) (by ecancel) ?_
  dsimp only [Reg64s.setXReg]
  refine step_ldp64 (r₀.X2.toBitVec + 16#64) rfl nofun nofun rfl (by ecancel) ?_
  dsimp only [Reg64s.setXReg]
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, rfl, by dsimp +zetaDelta only; simp, ha_val,
    by dsimp +zetaDelta only [beeuA]; simpa using hn_val, hn_val, ?_, ?_, hsf⟩ <;>
    (dsimp +zetaDelta only [beeuX, beeuY, val320, val256]; simp [UInt64.toNat_ofNat])

theorem condAdd_correct [PACFunction] [SymbolResolver] (side : Side) [WellFormedLayout side.condAdd] :
    FragmentSpec side.condAdd
      (fun s => s.regs.X14 = 0 ∧ beeuN s.regs % 2 = 1 ∧
        side.v s.regs + beeuN s.regs < 2 ^ 320)
      (fun s s' =>
        CoreEq s s' ∧ side.u s'.regs = side.u s.regs ∧
        side.other.u s'.regs = side.other.u s.regs ∧
        side.other.v s'.regs = side.other.v s.regs ∧
        s'.regs.X13 = s.regs.X13 ∧ s'.regs.X14 = s.regs.X14 ∧
        side.v s'.regs % 2 = 0 ∧
        side.v s'.regs % beeuN s.regs = side.v s.regs % beeuN s.regs ∧
        side.v s'.regs ≤ side.v s.regs + beeuN s.regs) := by
  rintro s ⟨h14, hN_odd, hlt⟩
  have hn320 : val320 s.regs.X0 s.regs.X1 s.regs.X2 s.regs.X30 s.regs.X14 = beeuN s.regs := by
    simp [beeuN, val320, h14]
  have hN_nn : 0 ≤ beeuN s.regs := val256_nonneg _ _ _ _
  have hodd_post {x' x n : Int} (heq : x' = x + n) (hx : x % 2 = 1) (hn : n % 2 = 1) :
      x' % 2 = 0 ∧ x' % n = x % n ∧ x' ≤ x + n :=
    ⟨by omega, by rw [heq, Int.add_emod_right], by omega⟩
  cases side <;> (
    dsimp only [Side.v, beeuX, beeuY] at hlt ⊢
    rw [start_eq_addrOf_zero]
    sym => kstep; tactic =>
    rename_i val
    cases hlsb : val.getLsbD 0 <;>
      (dsimp only [val] at hlsb; rw [BitVec.extractLsb'_eq_self] at hlsb)
    · simp only [beq_self_eq_true, ↓reduceIte]
      sym => kstep; tactic =>
      have h0 := mt (getLsbD_zero_iff _).mpr (Bool.eq_false_iff.mp hlsb)
      refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
        by dsimp only [val320, val256]; omega, rfl, by dsimp only; omega⟩
    · simp only [show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      sym => kstep; tactic =>
      have h1 := (getLsbD_zero_iff _).mp hlsb
      refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
        hodd_post ?_ (by dsimp only [val320, val256]; omega) hN_odd⟩
      dsimp only
      rw [← hn320, ← add320_val_of_lt _ _ _ _ _ _ _ _ _ _ (hn320.symm ▸ hlt)]
      dsimp +zetaDelta only
      simp [add0Carry, adcCarry, adcWord])

theorem shift1_correct [PACFunction] [SymbolResolver] (side : Side) [WellFormedLayout side.shift1] :
    FragmentSpec side.shift1
      (fun s => 0 < s.regs.X13.toNat ∧ side.v s.regs % 2 = 0)
      (fun s s' =>
        CoreEq s s' ∧ side.u s'.regs = side.u s.regs ∧
        side.other.u s'.regs = side.other.u s.regs ∧
        side.other.v s'.regs = side.other.v s.regs ∧
        s'.regs.X14 = s.regs.X14 ∧
        s'.regs.X13.toNat = s.regs.X13.toNat - 1 ∧
        (s'.status.z = true ↔ s.regs.X13.toNat = 1) ∧
        2 * side.v s'.regs = side.v s.regs) := by
  rintro s ⟨hx13, heven⟩
  have hlsr (v : BitVec 64) : ((v >>> 1).extractLsb' 0 63).zeroExtend 64 = v >>> 1 := by grind
  have hsub1 : (s.regs.X13.toBitVec - 1#64).toNat = s.regs.X13.toNat - 1 := by grind
  have hz1 : (s.regs.X13.toBitVec - 1#64 = 0#64) ↔ s.regs.X13.toNat = 1 := by grind
  cases side <;> (
    rw [start_eq_addrOf_zero]
    sym => kstep; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · dsimp +zetaDelta only
      simpa [UInt64.toNat_sub, UInt64.toNat_ofNat] using hsub1
    · dsimp +zetaDelta only
      simpa using hz1
    · dsimp only [Side.v, beeuX, beeuY] at heven ⊢
      conv => rhs; rw [← shift1_val320 _ _ _ _ _ heven]
      apply congrArg (2 * ·)
      dsimp +zetaDelta only [extr1]
      simp [hlsr])

theorem shiftLoop_correct [PACFunction] [SymbolResolver] (side : Side) [WellFormedLayout side.shiftLoop] :
    FragmentSpec side.shiftLoop
      (fun s => 0 < s.regs.X13.toNat ∧ s.regs.X14 = 0 ∧ beeuN s.regs % 2 = 1 ∧
        side.v s.regs + beeuN s.regs < 2 ^ 320)
      (fun s s' =>
        CoreEq s s' ∧ side.u s'.regs = side.u s.regs ∧
        side.other.u s'.regs = side.other.u s.regs ∧
        side.other.v s'.regs = side.other.v s.regs ∧
        ((2 : Int) ^ s.regs.X13.toNat * side.v s'.regs) % beeuN s.regs =
          side.v s.regs % beeuN s.regs ∧
        (2 : Int) ^ s.regs.X13.toNat * side.v s'.regs ≤
          side.v s.regs + ((2 : Int) ^ s.regs.X13.toNat - 1) * beeuN s.regs ∧
        side.v s'.regs < 2 ^ 319) := by
  rintro s ⟨hk_pos, h14, hN_odd, hvn⟩
  rw [start_eq_addrOf_zero]
  let k₀ := s.regs.X13.toNat
  have hN_lt : beeuN s.regs < 2 ^ 256 := val256_lt _ _ _ _
  have hstep {j : Nat} {v₀ v v₁ v₂ N : Int}
      (hmod : ((2 : Int) ^ j * v) % N = v₀ % N)
      (hbnd : (2 : Int) ^ j * v ≤ v₀ + ((2 : Int) ^ j - 1) * N)
      (hm1 : v₁ % N = v % N) (hle1 : v₁ ≤ v + N) (h2v : 2 * v₂ = v₁) :
      ((2 : Int) ^ (j + 1) * v₂) % N = v₀ % N ∧
        (2 : Int) ^ (j + 1) * v₂ ≤ v₀ + ((2 : Int) ^ (j + 1) - 1) * N := by
    refine ⟨by rw [Int.pow_succ, Int.mul_assoc, h2v, Int.mul_emod, hm1, ← Int.mul_emod, hmod], ?_⟩
    have := Int.mul_le_mul_of_nonneg_left (show 2 * v₂ ≤ v + N by omega)
      (Int.pow_nonneg (n := 2) (m := j) (by decide))
    rw [Int.pow_succ]
    grind
  refine tailrec_loop
    (onLoop := fun (i : Nat) st =>
      st.pc = side.shiftLoop.toExecutable.addrOf 0 ∧
      CoreEq s st.data ∧ side.u st.data.regs = side.u s.regs ∧
      side.other.u st.data.regs = side.other.u s.regs ∧
      side.other.v st.data.regs = side.other.v s.regs ∧
      st.data.regs.X14 = 0 ∧ 0 < i ∧ i ≤ k₀ ∧ st.data.regs.X13.toNat = i ∧
      side.v st.data.regs + beeuN s.regs < 2 ^ 320 ∧
      ((2 : Int) ^ (k₀ - i) * side.v st.data.regs) % beeuN s.regs =
        side.v s.regs % beeuN s.regs ∧
      (2 : Int) ^ (k₀ - i) * side.v st.data.regs ≤
        side.v s.regs + ((2 : Int) ^ (k₀ - i) - 1) * beeuN s.regs)
    (onExit := Function.const _ _)
    (· < ·) Nat.lt_wfRel.wf k₀
    ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, h14, hk_pos, Nat.le_refl _, rfl, hvn,
      by simp, by simp⟩
    ?_ (fun _ h => h)
  rintro i ⟨st, pc⟩ ⟨rfl, hcore, hu, hou, hov, hx14, hi_pos, hi_le, hx13, hvn', hmod, hbnd⟩
  dsimp only at hcore hu hou hov hx14 hx13 hvn' hmod hbnd
  have hcond := @condAdd_correct _ _ side
  have hsh1 := @shift1_correct _ _ side
  cases side <;> (
    refine step_at rfl ?_
    dsimp only [Directive.interp, Kraken.Effects.All]
    refine step_fragment 8 hcond rfl rfl (of_decide_eq_true rfl) (by decide)
      ⟨hx14, hcore.n.symm ▸ hN_odd, hcore.n.symm ▸ hvn'⟩ ?_
    rintro m₁ ⟨hc1, hu1, hou1, hov1, hx13_1, hx14_1, hev1, hm1, hle1⟩
    refine step_fragment 14 hsh1 rfl rfl (of_decide_eq_true rfl) (by decide)
      ⟨by rw [hx13_1, hx13]; exact hi_pos, hev1⟩ ?_
    rintro mid ⟨hc2, hu2, hou2, hov2, hx14_2, hx13_2, hz, h2v⟩
    rw [hcore.n] at hm1 hle1
    rw [hx13_1, hx13] at hx13_2 hz
    obtain ⟨hmod', hbnd'⟩ := hstep hmod hbnd hm1 hle1 h2v
    have hcore' := (hcore.trans hc1).trans hc2
    sym => kstep 1; tactic =>
    by_cases hi1 : i = 1
    · simp only [hz.mpr hi1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show k₀ - i + 1 = k₀ by omega] at hmod' hbnd'
      exact .done _ (.break ⟨rfl, hcore', hu2.trans (hu1.trans hu),
        hou2.trans (hou1.trans hou), hov2.trans (hov1.trans hov), hmod', hbnd',
        by dsimp only; omega⟩)
    · have hzf : mid.status.z = false := Bool.eq_false_iff.mpr (mt hz.mp hi1)
      simp only [hzf, Bool.not_false, ↓reduceIte]
      rw [show k₀ - i + 1 = k₀ - (i - 1) by omega] at hmod' hbnd'
      exact .done _ (.loop (i - 1) ⟨rfl, hcore', hu2.trans (hu1.trans hu),
        hou2.trans (hou1.trans hou), hov2.trans (hov1.trans hov),
        hx14_2.trans (hx14_1.trans hx14), by omega, by omega, hx13_2,
        by dsimp only; omega, hmod', hbnd'⟩
        (by omega) (fun _ h => h)))

theorem shift256_correct [PACFunction] [SymbolResolver] (side : Side) [WellFormedLayout side.shift256] :
    FragmentSpec side.shift256
      (fun s => s.regs.X13.toBitVec = ctzClamped (side.u0 s.regs) ∧
        ctzClamped (side.u0 s.regs) ≠ 0#64)
      (fun s s' =>
        CoreEq s s' ∧ side.v s'.regs = side.v s.regs ∧
        side.other.u s'.regs = side.other.u s.regs ∧
        side.other.v s'.regs = side.other.v s.regs ∧
        s'.regs.X13 = s.regs.X13 ∧ s'.regs.X14 = 0 ∧
        (2 : Int) ^ s.regs.X13.toNat * side.u s'.regs = side.u s.regs ∧
        (side.u s'.regs % 2 = 0 → s.regs.X13.toNat = 63)) := by
  rintro s ⟨hx13, hnz⟩
  have hk : s.regs.X13.toNat = (ctzClamped (side.u0 s.regs)).toNat := by
    rw [← UInt64.toNat_toBitVec, hx13]
  cases side <;> (
    dsimp only [Side.u, Side.u0, beeuB, beeuA] at hx13 hnz hk ⊢
    rw [start_eq_addrOf_zero]
    sym => kstep; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · apply UInt64.eq_of_toBitVec_eq
      dsimp +zetaDelta only
      simp
    · dsimp +zetaDelta only
      simp only [BitVec.extractLsb'_eq_self, Int64.toInt_zero, Int.toNat_zero,
        BitVec.shiftLeft_zero, hk, hx13]
      exact shift256_spec _ _ _ _ hnz)

theorem shiftPhase_correct [PACFunction] [SymbolResolver] (side : Side) [WellFormedLayout side.shiftPhase] :
    FragmentSpec side.shiftPhase
      (fun s => s.regs.X15.toBitVec = (side.u0 s.regs).toBitVec.reverse ∧
        beeuN s.regs % 2 = 1 ∧ side.v s.regs < 2 ^ 319)
      (fun s s' =>
        CoreEq s s' ∧ side.other.u s'.regs = side.other.u s.regs ∧
        side.other.v s'.regs = side.other.v s.regs ∧
        ∃ k, ShiftRel (beeuN s.regs) (side.u s.regs) (side.v s.regs)
          (side.u s'.regs) (side.v s'.regs) k) := by
  rintro s ⟨hx15, hN_odd, hv_lt⟩
  have hN_lt : beeuN s.regs < 2 ^ 256 := val256_lt _ _ _ _
  have h256 := @shift256_correct _ _ side
  have hloop := @shiftLoop_correct _ _ side
  generalize hu0 : side.u0 s.regs = u0 at hx15
  cases side <;> (
    rw [start_eq_addrOf_zero]
    sym => kstep; tactic =>
    rename_i v0 val
    have hvv : val = v0.clz := BitVec.extractLsb'_eq_self
    have hclz : v0.clz = ctzClamped u0 := by
      dsimp +zetaDelta only [ctzClamped]; simp [hx15]
    by_cases hk : val = 0#64
    · simp only [hk, show (0#64 == (0 : BitVec 64)) = true from rfl, ↓reduceIte]
      sym => kstep; tactic =>
      obtain ⟨_, _, hlsb⟩ := ctzClamped_spec u0
      rw [← hclz, ← hvv, hk, BitVec.toNat_ofNat] at hlsb
      have ht := (getLsbD_zero_iff _).mp (hlsb.resolve_right (by decide))
      subst u0
      exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, 0,
        ⟨by simp [Side.u, beeuB, beeuA], by simp [Side.v, beeuX, beeuY],
          by simp [Side.v, beeuX, beeuY], hv_lt,
          fun h => by dsimp only [Side.u, Side.u0, beeuB, beeuA, val256] at h ht; omega,
          fun h => by dsimp only [Side.u, Side.u0, beeuB, beeuA, val256] at h ht; omega⟩⟩
    · simp only [show (val == (0 : BitVec 64)) = false from beq_eq_false_iff_ne.mpr hk,
        Bool.false_eq_true, ↓reduceIte]
      dsimp only [Kraken.Effects.All]
      have hnz : v0.clz ≠ 0#64 := hvv ▸ hk
      have hk_pos : 0 < v0.clz.toNat := BitVec.toNat_pos_of_ne_zero hnz
      refine step_fragment 15 h256 rfl rfl (of_decide_eq_true rfl) (by decide)
        ⟨by dsimp only [Side.u0] at hu0 ⊢; exact hu0 ▸ hclz,
          by dsimp only [Side.u0] at hu0 ⊢; exact hu0 ▸ hclz ▸ hnz⟩ ?_
      rintro s₂ ⟨hc2, hv2, hou2, hov2, hx13_2, hx14_2, hsh, hpar⟩
      refine step_fragment 30 hloop rfl rfl (of_decide_eq_true rfl) (by decide)
        ⟨by rwa [hx13_2], hx14_2, by rwa [hc2.n],
          by
            have hn2 := hc2.n
            dsimp only [Side.v, beeuX, beeuY, beeuN] at hv2 hn2 hv_lt hN_lt ⊢
            omega⟩ ?_
      rintro s₃ ⟨hc3, hu3, hou3, hov3, hmod, hbnd, hv_lt'⟩
      refine step_at rfl ?_
      refine .done _ ⟨rfl, { hc2.trans hc3 with }, hou3.trans hou2, hov3.trans hov2, v0.clz.toNat,
        by rw [hu3]; exact hsh,
        by rwa [hx13_2, hc2.n, hv2] at hmod,
        by rwa [hx13_2, hc2.n, hv2] at hbnd,
        hv_lt', fun _ => hk_pos, fun hev => hpar (hu3 ▸ hev)⟩)

theorem update_correct [PACFunction] [SymbolResolver] [WellFormedLayout mainLoop] :
    CallSpec mainLoop (some ".Lbeeu_update_B_X_or_A_Y") (mainLoop.toExecutable.addrOf 0)
      (fun s => beeuX s.regs + beeuY s.regs < 2 ^ 320)
      (fun s s' =>
        CoreEq s s' ∧
        if beeuA s.regs ≤ beeuB s.regs then
          beeuB s'.regs = beeuB s.regs - beeuA s.regs ∧ beeuA s'.regs = beeuA s.regs ∧
          beeuX s'.regs = beeuX s.regs + beeuY s.regs ∧ beeuY s'.regs = beeuY s.regs
        else
          beeuB s'.regs = beeuB s.regs ∧ beeuA s'.regs = beeuA s.regs - beeuB s.regs ∧
          beeuX s'.regs = beeuX s.regs ∧ beeuY s'.regs = beeuY s.regs + beeuX s.regs)
      (of_decide_eq_true rfl) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 68) rfl]
  intro s hxy
  obtain ⟨hc_iff, hsub_ba⟩ := sub256_spec s.regs.X25 s.regs.X26 s.regs.X27 s.regs.X28
    s.regs.X21 s.regs.X22 s.regs.X23 s.regs.X24
  sym => kstep; tactic =>
  refine effects_all_ite (fun hc => ?_) (fun hc => ?_) <;>
    (dsimp +zetaDelta only at hc; simp only [BitVec.extractLsb'_eq_self, Int64.toInt_zero,
      Int.toNat_zero, BitVec.shiftLeft_zero, UInt64.toNat_toBitVec] at hc)
  · have hge : beeuA s.regs ≤ beeuB s.regs := hc_iff.mp hc
    sym => kstep 10; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [ite_eq_left hge]
    refine ⟨?_, rfl, ?_, rfl⟩
    · dsimp only [beeuB, beeuA]
      rw [← hsub_ba hge]
      dsimp +zetaDelta only
      simp
    · dsimp only [beeuX, beeuY]
      rw [← add320_val_of_lt _ _ _ _ _ _ _ _ _ _ hxy]
      dsimp +zetaDelta only
      simp [add0Carry, adcCarry, adcWord]
  · have hge : ¬ beeuA s.regs ≤ beeuB s.regs := mt hc_iff.mpr (Bool.eq_false_iff.mp hc)
    sym => kstep 10; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [ite_eq_right hge]
    refine ⟨rfl, ?_, rfl, ?_⟩
    · dsimp only [beeuB, beeuA] at hge ⊢
      rw [← (sub256_spec _ _ _ _ _ _ _ _).2 (by omega)]
      dsimp +zetaDelta only
      simp [sub0Carry, sbcCarry, sbcWord]
    · dsimp only [beeuX, beeuY] at hxy ⊢
      rw [← add320_val_of_lt _ _ _ _ _ _ _ _ _ _ (by omega)]
      dsimp +zetaDelta only
      simp [add0Carry, adcCarry, adcWord]

public theorem mainLoop_correct [PACFunction] [SymbolResolver] [WellFormedLayout mainLoop] (a n : Int)
    (h_a_nn : 0 ≤ a) (h_a_le : a ≤ n) (h_n_pos : 0 < n) (h_n_odd : n % 2 = 1) :
    FragmentSpec mainLoop
      (fun s => beeuB s.regs = a ∧ beeuA s.regs = n ∧ beeuN s.regs = n ∧
        beeuX s.regs = 1 ∧ beeuY s.regs = 0)
      (fun s s' =>
        CoreEq s s' ∧
        (a * beeuY s'.regs + beeuA s'.regs) % n = 0 ∧
        (beeuA s'.regs = 1 ↔ Int.gcd a n = 1)) := by
  rintro s ⟨hB, hA, hN, hX, hY⟩
  rw [start_eq_addrOf_zero mainLoop]
  have hN_lt : n < 2 ^ 256 := hN ▸ val256_lt _ _ _ _
  have hI0 : BeeuInv a n 0 0 (beeuB s.regs) (beeuA s.regs) (beeuX s.regs) (beeuY s.regs) := by
    rw [hB, hA, hX, hY]
    exact ⟨Int.gcd_comm _ _, h_a_nn, h_n_pos, by simp, by simp, by simpa, by simp,
      by omega, fun _ => by omega, by omega, fun _ => by omega⟩
  refine tailrec_loop
    (onLoop := fun (g : Nat × Nat × Nat) st =>
      st.pc = mainLoop.toExecutable.addrOf 0 ∧ CoreEq s st.data ∧
      (beeuB st.data.regs + beeuA st.data.regs).toNat = g.1 ∧
      BeeuInv a n g.2.1 g.2.2 (beeuB st.data.regs) (beeuA st.data.regs)
        (beeuX st.data.regs) (beeuY st.data.regs))
    (onExit := Function.const _ _)
    (fun g' g => g'.1 < g.1) (InvImage.wf Prod.fst Nat.lt_wfRel.wf)
    ((beeuB s.regs + beeuA s.regs).toNat, 0, 0)
    ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, hI0⟩ ?_ (fun _ h => h)
  rintro ⟨v, σ, τ⟩ ⟨st, pc⟩ ⟨rfl, hcore, hv, hI⟩
  dsimp only at hcore hv hI
  have hstN : beeuN st.regs = n := hcore.n.trans hN
  sym => kstep; tactic =>
  rename_i val14
  have hv14 : val14 = st.regs.X25.toBitVec ||| st.regs.X26.toBitVec |||
      st.regs.X27.toBitVec ||| st.regs.X28.toBitVec := by
    dsimp +zetaDelta only; simp
  by_cases hB0 : beeuB st.regs = 0
  · have hcond : (val14 == (0 : BitVec 64)) = true :=
      beq_iff_eq.mpr (hv14 ▸ (val256_eq_zero_iff _ _ _ _).mp hB0)
    simp only [hcond, ↓reduceIte]
    sym => kstep; tactic =>
    have hg := hI.gcd_eq
    rw [hB0, Int.gcd_zero] at hg
    have hAp := hI.A_pos
    refine .done _ (.break ⟨rfl, { hcore with }, hI.Y_inv, ?_⟩)
    dsimp only [beeuA] at hg hAp ⊢
    rw [← hg]
    omega
  · have hcond : (val14 == (0 : BitVec 64)) = false :=
      beq_eq_false_iff_ne.mpr (hv14 ▸ mt (val256_eq_zero_iff _ _ _ _).mpr hB0)
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Kraken.Effects.All]
    have hB_pos : 0 < beeuB st.regs := by
      have := hI.B_nonneg
      omega
    obtain ⟨hX_lt, hY_lt, hM_le⟩ := hI.bounds hB_pos h_n_pos hN_lt
    refine step_fragment 37 (shiftPhase_correct .bx) rfl rfl (of_decide_eq_true rfl) (by decide)
      ⟨by dsimp +zetaDelta only [Side.u0]; simp, hstN.symm ▸ h_n_odd, hX_lt⟩ ?_
    rintro s₁ ⟨hc1, hA1, hY1, k₁, hs1⟩
    dsimp only [Side.u, Side.v, Side.other, beeuN, beeuB, beeuA, beeuX, beeuY] at hA1 hY1 hs1
    have hs1N : beeuN s₁.regs = n := hc1.n.trans hstN
    have hstN' : val256 st.regs.X0 st.regs.X1 st.regs.X2 st.regs.X30 = n := hstN
    rw [hstN'] at hs1
    sym => kstep 1; tactic =>
    refine step_fragment 69 (shiftPhase_correct .ay) rfl rfl (of_decide_eq_true rfl) (by decide)
      ⟨by dsimp +zetaDelta only [Side.u0]; simp, hs1N.symm ▸ h_n_odd,
        by
          dsimp only [Side.v, beeuY]
          rw [hY1]
          exact hY_lt⟩ ?_
    rintro s₂ ⟨hc2, hB2, hX2, k₂, hs2⟩
    dsimp only [Side.u, Side.v, Side.other, beeuN, beeuB, beeuA, beeuX, beeuY] at hB2 hX2 hs2
    have hs1N' : val256 s₁.regs.X0 s₁.regs.X1 s₁.regs.X2 s₁.regs.X30 = n := hs1N
    rw [hs1N', hA1, hY1] at hs2
    have hupd := (Kraken.CallSpec.eq_of_findIdx? (k := 68) rfl).mp update_correct
    have h68 : mainLoop.toExecutable.addrOf 69 = mainLoop.toExecutable.addrOf 68 := by
      have h := mainLoop.toExecutable.addrOf_succ (n := 68)
        (c := { directive := .label ".Lbeeu_update_B_X_or_A_Y", size := 0 })
        (by simp [Layout.apply_getElem?, Layout.size,
          show mainLoop[68]? = some (.label ".Lbeeu_update_B_X_or_A_Y") from rfl])
      simpa using h
    rw [h68]
    have hxy : beeuX s₂.regs + beeuY s₂.regs < 2 ^ 320 := by
      have := hs1.v_lt
      have := hs2.v_lt
      dsimp only [beeuX, beeuY]
      rw [hX2]
      omega
    refine eventually_weaken _ _ _ _ ?_ (hupd s₂ hxy)
    rintro ⟨s₃, pc₃⟩ ⟨hpc₃, hc3, hbr⟩
    dsimp only at hpc₃ hc3 hbr
    rw [← hB2, ← hX2] at hs1
    obtain ⟨hlt, hI'⟩ := hI.step h_n_pos h_n_odd hM_le hB_pos hs1 hs2 hbr
    exact .loop ((beeuB s₃.regs + beeuA s₃.regs).toNat, σ + k₁, τ + k₂)
      ⟨hpc₃, ((hcore.trans { hc1 with }).trans { hc2 with }).trans hc3, rfl, hI'⟩
      (hv ▸ hlt) (fun _ h => h)

theorem reductionLoop_correct [PACFunction] [SymbolResolver] [WellFormedLayout reductionLoop] :
    FragmentSpec reductionLoop
      (fun s => s.regs.X14 = 0 ∧ 0 < beeuN s.regs)
      (fun s s' =>
        CoreEq s s' ∧ beeuY s'.regs = beeuY s.regs % beeuN s.regs) := by
  rintro s ⟨h14, hN_pos⟩
  rw [start_eq_addrOf_zero reductionLoop]
  refine tailrec_loop
    (onLoop := fun (v : Nat) st =>
      st.pc = reductionLoop.toExecutable.addrOf 0 ∧ CoreEq s st.data ∧
      st.data.regs.X14 = 0 ∧
      beeuY st.data.regs % beeuN s.regs = beeuY s.regs % beeuN s.regs ∧
      (beeuY st.data.regs).toNat = v)
    (onExit := Function.const _ _)
    (· < ·) Nat.lt_wfRel.wf (beeuY s.regs).toNat
    ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, h14, rfl, rfl⟩ ?_ (fun _ h => h)
  rintro v ⟨st, pc⟩ ⟨rfl, hcore, hx14, hmod, hv⟩
  dsimp only at hcore hx14 hmod hv
  obtain ⟨hc_iff, hsub⟩ := sub320_spec st.regs.X8 st.regs.X9 st.regs.X10 st.regs.X11 st.regs.X12
    st.regs.X0 st.regs.X1 st.regs.X2 st.regs.X30 st.regs.X14
  rw [show val320 st.regs.X0 st.regs.X1 st.regs.X2 st.regs.X30 st.regs.X14 = beeuN st.regs by
    simp [beeuN, val320, hx14]] at hc_iff hsub
  sym => kstep; tactic =>
  refine effects_all_ite (fun hc => ?_) (fun hc => ?_) <;>
    (dsimp +zetaDelta only at hc; simp only [BitVec.extractLsb'_eq_self, Int64.toInt_zero,
      Int.toNat_zero, BitVec.shiftLeft_zero, UInt64.toNat_toBitVec] at hc)
  · have hge : beeuN st.regs ≤ beeuY st.regs := hc_iff.mp hc
    have hdec : (beeuY st.regs - beeuN st.regs).toNat < v := by
      have := hcore.n
      omega
    refine .done _ (.loop (beeuY st.regs - beeuN st.regs).toNat ⟨rfl, { hcore with }, hx14, ?_⟩
      hdec (fun _ h => h))
    dsimp only [beeuY] at hmod
    dsimp +zetaDelta only [beeuY]
    simp only [BitVec.extractLsb'_eq_self, Int64.toInt_zero, Int.toNat_zero,
      BitVec.shiftLeft_zero, UInt64.toNat_toBitVec, hc, ↓reduceIte, hsub hge,
      hcore.n, Int.sub_emod_right, hmod, and_self]
  · have hlt : beeuY st.regs < beeuN st.regs :=
      Int.not_le.mp (mt hc_iff.mpr (Bool.eq_false_iff.mp hc))
    refine .done _ (.break ⟨rfl, { hcore with }, ?_⟩)
    rw [← hmod, Int.emod_eq_of_lt (by dsimp only [beeuY, val320, val256]; omega) (hcore.n ▸ hlt)]
    dsimp +zetaDelta only [beeuY]
    simp only [BitVec.extractLsb'_eq_self, Int64.toInt_zero, Int.toNat_zero,
      BitVec.shiftLeft_zero, UInt64.toNat_toBitVec, hc, Bool.false_eq_true, ↓reduceIte,
      UInt64.ofBitVec_toBitVec]

public theorem postLoop_correct [PACFunction] [SymbolResolver] [WellFormedLayout postLoop]
    (r₀ : Reg64s) (out_bs : List UInt8) (R : DataMem → Prop)
    (h_align : r₀.SP.toBitVec % 16#64 = 0#64) (h_out_len : out_bs.length = 32) :
    FragmentSpec postLoop
      (fun s =>
        let sp' := r₀.SP.toBitVec - 112#64
        s.regs.SP.toBitVec = sp' ∧ 0 < beeuN s.regs ∧
        (s.dmem =⋆ StackFrame r₀ sp' ⋆ Eq (out_bs.At r₀.X0.toBitVec) ⋆ R))
      (fun s s' =>
        s'.regs.X29 = s.regs.X29 ∧
        if beeuA s.regs = 1 then
          s'.regs.X0.toBitVec = 1#64 ∧
          ∃ out_bs' : List UInt8, out_bs'.length = 32 ∧
            Int.ofBytes out_bs' = beeuN s.regs - beeuY s.regs % beeuN s.regs ∧
            (s'.dmem =⋆ StackFrame r₀ (r₀.SP.toBitVec - 112#64) ⋆
              Eq (out_bs'.At r₀.X0.toBitVec) ⋆ R)
        else
          s'.regs.X0.toBitVec = 0#64 ∧ s'.dmem = s.dmem) := by
  rintro s ⟨h_sp, h_n_pos, h_mem⟩
  dsimp only at h_sp h_mem ⊢
  rw [start_eq_addrOf_zero postLoop]
  sym => kstep; tactic =>
  rename_i val14
  have hv14 : val14 = s.regs.X21.toBitVec - 1#64 ||| s.regs.X22.toBitVec |||
      s.regs.X23.toBitVec ||| s.regs.X24.toBitVec := by
    dsimp +zetaDelta only; simp
  by_cases hA : beeuA s.regs = 1
  · have hz : val14 = 0#64 := hv14 ▸ (val256_eq_one_iff _ _ _ _).mp hA
    simp only [show (val14 != (0 : BitVec 64)) = false from bne_eq_false_iff_eq.mpr hz,
      Bool.false_eq_true, ↓reduceIte]
    dsimp only [Kraken.Effects.All]
    refine step_fragment 17 reductionLoop_correct rfl rfl (of_decide_eq_true rfl) (by decide)
      ⟨UInt64.eq_of_toBitVec_eq (by dsimp +zetaDelta only at hz ⊢; simpa using hz), h_n_pos⟩ ?_
    rintro ⟨regs, status, tpidrEL0, pauth, dmem⟩ ⟨⟨hd1, hsp1, hx29_1, hn1⟩, hY1⟩
    dsimp only [beeuN, beeuY] at hd1 hsp1 hx29_1 hn1 hY1
    have hlt : val320 regs.X8 regs.X9 regs.X10 regs.X11 regs.X12 <
        val256 regs.X0 regs.X1 regs.X2 regs.X30 := by
      rw [hY1, hn1]
      exact Int.emod_lt_of_pos _ h_n_pos
    have hN_lt : val256 regs.X0 regs.X1 regs.X2 regs.X30 < 2 ^ 256 := val256_lt _ _ _ _
    have hY_nn := val256_nonneg regs.X8 regs.X9 regs.X10 regs.X11
    have hY256 : val256 regs.X8 regs.X9 regs.X10 regs.X11 =
        val320 regs.X8 regs.X9 regs.X10 regs.X11 regs.X12 := by
      dsimp only [val320] at hlt ⊢; omega
    have hsub := (sub256_spec regs.X0 regs.X1 regs.X2 regs.X30
      regs.X8 regs.X9 regs.X10 regs.X11).2 (by omega)
    have h_sp1 : regs.SP.toBitVec = r₀.SP.toBitVec - 112#64 := by rwa [hsp1]
    have h_mem1 : dmem =⋆ StackFrame r₀ (r₀.SP.toBitVec - 112#64) ⋆
        Eq (out_bs.At r₀.X0.toBitVec) ⋆ R := by rwa [hd1]
    generalize hsp' : r₀.SP.toBitVec - 112#64 = sp' at h_sp1 h_mem1 ⊢
    have hal' : sp' % 16#64 = 0#64 := by grind
    have h_out : dmem =⋆ Owned 32 r₀.X0.toBitVec ⋆ (StackFrame r₀ sp' ⋆ R) :=
      Owned.intro (by ecancel) h_out_len
    rw [show (32 : Nat) = 16 + 16 from rfl, Owned.split 16 16 _ (by decide)] at h_out
    sym => kstep 5; tactic =>
    dsimp only
    simp only [BitVec.extractLsb'_eq_self, h_sp1, hal', bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl]
    rw [load_sep _ (sp' + 96#64) .W64 _ r₀.X0.toBytes _
      (by dsimp only [StackFrame, PairAt, UInt64.At] at h_mem1; ecancel) r₀.X0.toBytes_length,
      Kraken.Effects.All_require_read_access]
    dsimp only [Kraken.Effects.All]
    rw [UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    refine step_stp64 r₀.X0.toBitVec rfl nofun nofun (BitVec.add_zero _) (by ecancel)
      fun dmem h_out => ?_
    dsimp only [Reg64s.getXReg] at h_out
    refine step_stp64 (r₀.X0.toBitVec + 16#64) rfl nofun nofun rfl (by ecancel)
      fun dmem h_out => ?_
    dsimp only [Reg64s.getXReg] at h_out
    sym => kstep; tactic =>
    obtain ⟨hlen, hval, heq⟩ := pairs_to_bytes32 _ _ _ _ r₀.X0.toBitVec
    refine .done _ ⟨rfl, hx29_1, ?_⟩
    rw [ite_eq_left hA]
    refine ⟨rfl, _, hlen, ?_, by rw [← heq]; ecancel⟩
    rw [hval]
    dsimp only [beeuN, beeuY]
    rw [← hY1, ← hn1, ← hY256, ← hsub]
    dsimp +zetaDelta only
    simp
  · have hnz : val14 ≠ 0#64 := hv14 ▸ mt (val256_eq_one_iff _ _ _ _).mpr hA
    simp only [show (val14 != (0 : BitVec 64)) = true from bne_iff_ne.mpr hnz, ↓reduceIte]
    sym => kstep; tactic =>
    refine .done _ ⟨rfl, rfl, ?_⟩
    rw [ite_eq_right hA]
    exact ⟨by dsimp +zetaDelta only; simp, rfl⟩

public theorem finish_correct [PACFunction] [SymbolResolver] [WellFormedLayout finish] (t : MachineData) (ra : Int64)
    (h_align : t.regs.SP.toBitVec % 16#64 = 0#64) (h_lr : t.regs.X30.toBitVec = ra.toBitVec) :
    CallSpec finish none ra
      (fun s => s.regs.X29.toBitVec = t.regs.SP.toBitVec - 112#64 ∧
        ∃ R, s.dmem =⋆ StackFrame t.regs (t.regs.SP.toBitVec - 112#64) ⋆ R)
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.regs.X0.toBitVec = s.regs.X0.toBitVec ∧
        s'.regs.SP.toBitVec = t.regs.SP.toBitVec ∧ AAPCS64.SavedRegs t s') := by
  rintro ⟨regs, status, tpidrEL0, pauth, dmem⟩ ⟨h_x29, R, h_mem⟩
  dsimp only [StackFrame] at h_x29 h_mem ⊢
  rw [start_eq_addrOf_zero finish]
  generalize hsp' : t.regs.SP.toBitVec - 112#64 = sp' at h_x29 h_mem
  have hal' : sp' % 16#64 = 0#64 := by grind
  sym => kstep 1; tactic =>
  dsimp +zetaDelta only
  simp only [BitVec.extractLsb'_eq_self, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
    BitVec.add_zero, h_x29]
  refine step_ldp64 (sp' + 16#64) rfl nofun (fun _ => hal') rfl (by ecancel) ?_
  dsimp only [Reg64s.setXReg]
  refine step_ldp64 (sp' + 32#64) rfl nofun (fun _ => hal') rfl (by ecancel) ?_
  dsimp only [Reg64s.setXReg]
  refine step_ldp64 (sp' + 48#64) rfl nofun (fun _ => hal') rfl (by ecancel) ?_
  dsimp only [Reg64s.setXReg]
  refine step_ldp64 (sp' + 64#64) rfl nofun (fun _ => hal') rfl (by ecancel) ?_
  dsimp only [Reg64s.setXReg]
  refine step_ldp64 (sp' + 80#64) rfl nofun (fun _ => hal') rfl (by ecancel) ?_
  dsimp only [Reg64s.setXReg]
  refine step_ldp64 sp' rfl nofun (fun _ => hal') rfl (by ecancel) ?_
  dsimp only [Reg64s.setRegOrSp, Reg64s.setRegOrSp64, Reg64s.setXReg]
  sym => kstep 1; tactic =>
  refine .done _ ⟨?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp +zetaDelta only
    simp only [BitVec.extractLsb'_eq_self, h_lr]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  · simp only [show BitVec.ofInt 64 (Int64.toInt 112) = 112#64 from rfl, ← hsp']
    exact BitVec.sub_add_cancel _ _

end Examples.P256Beeu
