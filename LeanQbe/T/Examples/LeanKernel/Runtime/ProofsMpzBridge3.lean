/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Soundness Proofs for Direct Raw-Limb `LkMpz` Bitwise & Shifts (`ProofsMpzBridge3`)

`Γ`-parametric FrameCalc WP soundness proofs (`framecalc.check true`, `<= std3`, `0` `sorry`) for
the `6` bitwise & shift operations in `Runtime/MpzBridge.lean`, reusing `bn_zero`, `bn_bitwise`,
`bn_shl`, `bn_shr` (`Runtime.Spec.BigNum`) and `lk_finish_mpz_limbs` (`Runtime.ProofsMpzBridge`):
- `lk_nat_bitwise_slow` (`op ∈ {0, 1, 2}` -> `Nat.land` / `Nat.lor` / `Nat.xor`),
- `lk_nat_land`, `lk_nat_lor`, `lk_nat_lxor`,
- `lk_nat_shl` (exact `aVal <<< bVal` with `0 << b = 0` fast path and `UINT_MAX` bound),
- `lk_nat_shr` (exact `aVal >>> bVal`, supporting aliased `a = b`).
-/

set_option autoImplicit false
set_option Elab.async false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge3

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.C0Grind LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.LeanLCNF.Runtime.Ref LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Pure Models & Public Specifications -/

public section

/-- Pure bitwise `Nat` result for `lk_nat_bitwise_slow` (`0 = land`, `1 = lor`, `2 = xor`). -/
@[expose] def lkBwNatRes (op : BitVec 64) (aVal bVal : Nat) : Nat :=
  if op = 0#64 then Nat.land aVal bVal
  else if op = 1#64 then Nat.lor aVal bVal
  else Nat.xor aVal bVal

/-- Canonical `LkObj` `Nat` postcondition allowing OOM `0#64` on temporary limb allocation even
when `resVal ≤ lkMaxSmallNat` (used by shrinking ops `land`, `lxor`, `shr`). -/
@[expose] def LkNatOutMaybeOom (rt : BitVec 64) (regs : List RegionEntry) (live : AllocMap)
    (rm : LkRtMeta) (resVal : Nat) (p : BitVec 64) (F : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  (p = 0#64 ∧
   ∃ regs', SameRegionsGeom regs regs' ∧
     (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ F) m') ∨
  LkNatOut rt regs live rm resVal p F m'

/-- `lk_nat_bitwise_slow(rt, op, a, b) -> canonical LkObj(lkBwNatRes op aVal bVal)` for disjoint
`LkNatMem a aVal ⋆ LkNatMem b bVal` and `op ∈ {0, 1, 2}`. -/
@[expose] def lkNatBitwiseSlowSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, op, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (aVal bVal : Nat) (R : Mem 64 → Prop),
      (op = 0#64 ∨ op = 1#64 ∨ op = 2#64) ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m ∧
      ∀ p m',
        LkNatOutMaybeOom rt regs live rm (lkBwNatRes op aVal bVal) p
          (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m' →
        Q (p, ()) m'

/-- `lk_nat_land(rt, pool, a, b) -> canonical LkObj(Nat.land aVal bVal)` (`pool` ignored). -/
@[expose] def lkNatLandSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (aVal bVal : Nat) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m ∧
      ∀ p m',
        LkNatOutMaybeOom rt regs live rm (Nat.land aVal bVal) p
          (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m' →
        Q (p, ()) m'

/-- `lk_nat_lor(rt, pool, a, b) -> canonical LkObj(Nat.lor aVal bVal)` (`pool` ignored). -/
@[expose] def lkNatLorSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (aVal bVal : Nat) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m ∧
      ∀ p m',
        LkNatOut rt regs live rm (Nat.lor aVal bVal) p
          (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m' →
        Q (p, ()) m'

/-- `lk_nat_lxor(rt, pool, a, b) -> canonical LkObj(Nat.xor aVal bVal)` (`pool` ignored). -/
@[expose] def lkNatLxorSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (aVal bVal : Nat) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m ∧
      ∀ p m',
        LkNatOutMaybeOom rt regs live rm (Nat.xor aVal bVal) p
          (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m' →
        Q (p, ()) m'

/-- `lk_nat_shl(rt, pool, a, b) -> canonical LkObj(aVal <<< bVal)` (`pool` ignored, aliased `a = b`
safe; `0 <<< b = 0` unconditionally and `b > 0xFFFFFFFF` / overflow returns `0#64` in `LkNatOut`).
-/
@[expose] def lkNatShlSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (aVal bVal : Nat) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m ∧
      ∀ p m',
        LkNatOut rt regs live rm (aVal <<< bVal) p (LkNatPairMem a b aVal bVal ⋆ R) m' →
        Q (p, ()) m'

/-- `lk_nat_shr(rt, pool, a, b) -> canonical LkObj(aVal >>> bVal)` (`pool` ignored, aliased `a = b`
safe). -/
@[expose] def lkNatShrSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (aVal bVal : Nat) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m ∧
      ∀ p m',
        LkNatOutMaybeOom rt regs live rm (aVal >>> bVal) p (LkNatPairMem a b aVal bVal ⋆ R) m' →
        Q (p, ()) m'

theorem lkNatBitwiseSlowSpec_xfree : lkNatBitwiseSlowSpec.XFree := by xfree
theorem lkNatLandSpec_xfree : lkNatLandSpec.XFree := by xfree
theorem lkNatLorSpec_xfree : lkNatLorSpec.XFree := by xfree
theorem lkNatLxorSpec_xfree : lkNatLxorSpec.XFree := by xfree
theorem lkNatShlSpec_xfree : lkNatShlSpec.XFree := by xfree
theorem lkNatShrSpec_xfree : lkNatShrSpec.XFree := by xfree

end

/-! ## 2. Private Arithmetic, Region & Separation Helpers -/

private theorem wp_call_spec {Γ : Env} {fn : String} {as bs rs : List Ty}
    {S : Spec as bs} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call fn args k) m :=
  wp_call_of_spec args k (hHas _ m _ X hPre)

private theorem sameRegionsGeom_refl (regs : List RegionEntry) : SameRegionsGeom regs regs :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem and_one_eq_zero_of_not_scalar {o : BitVec 64}
    (h : isTaggedScalar o = false) : (o &&& 1#64) = 0#64 := by
  unfold isTaggedScalar at h
  simpa [bne] using h

private theorem and_one_eq_one_of_scalar {o : BitVec 64}
    (h : isTaggedScalar o = true) : (o &&& 1#64) = 1#64 := by
  have hne : (o &&& 1#64) ≠ 0#64 := bne_iff_ne.mp h
  apply BitVec.eq_of_toNat_eq
  have hmod : (o &&& 1#64).toNat = o.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hne0 : (o &&& 1#64).toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
  change (o &&& 1#64).toNat = 1
  omega

private theorem lkBox_eq_shl1 (x : BitVec 64) :
    (x <<< (1 : BitVec 64)) ||| (1 : BitVec 64) = lkBox x := by
  unfold lkBox; rw [BitVec.shiftLeft_eq']; rfl

private theorem bv64_shr1_toNat {o : BitVec 64} {n : Nat} (h : (lkUnbox o).toNat = n) :
    (o >>> (1 : BitVec 64)).toNat = n := by
  simpa [lkUnbox, BitVec.ushiftRight_eq'] using h

private theorem bv64_shr1_eq_ofNat {o : BitVec 64} {n : Nat} (h : (lkUnbox o).toNat = n)
    (hlt : n < 2 ^ 64) : (o >>> (1 : BitVec 64)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_shr1_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem lkBox_zero_eq_one : lkBox (BitVec.ofNat 64 0) = 1#64 := by decide

private theorem lkBox_ne_one_of_pos {n : Nat} (hpos : 0 < n) (hle : n ≤ lkMaxSmallNat) :
    lkBox (BitVec.ofNat 64 n) ≠ 1#64 := by
  intro heq
  have h1 := lkBox_unbox_small (BitVec.ofNat 64 n)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
        exact hle)
  have h2 := congrArg BitVec.toNat (h1.symm.trans (congrArg lkUnbox heq))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)] at h2
  have h3 : (lkUnbox 1#64).toNat = 0 := by decide
  omega

private theorem mpz_ne_one_of_not_scalar {o : BitVec 64} (h : isTaggedScalar o = false) :
    o ≠ 1#64 := by
  intro heq; subst heq; exact Bool.noConfusion h

private theorem sep_or_l {P1 P2 Q : Mem 64 → Prop} {m : Mem 64} :
    ((fun f => P1 f ∨ P2 f) ⋆ Q) m ↔ (P1 ⋆ Q) m ∨ (P2 ⋆ Q) m := by
  constructor
  · intro h
    rcases sep_iff.mp h with ⟨m1, m2, hm, hd, h1 | h2, hQ⟩
    · exact Or.inl (sep_iff.mpr ⟨m1, m2, hm, hd, h1, hQ⟩)
    · exact Or.inr (sep_iff.mpr ⟨m1, m2, hm, hd, h2, hQ⟩)
  · rintro (h | h)
    · rcases sep_iff.mp h with ⟨m1, m2, hm, hd, h1, hQ⟩
      exact sep_iff.mpr ⟨m1, m2, hm, hd, Or.inl h1, hQ⟩
    · rcases sep_iff.mp h with ⟨m1, m2, hm, hd, h2, hQ⟩
      exact sep_iff.mpr ⟨m1, m2, hm, hd, Or.inr h2, hQ⟩

private theorem lkNatMem_scalar_props {o : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ lkMaxSmallNat) (hm : (LkNatMem o n ⋆ R) m) :
    o = lkBox (BitVec.ofNat 64 n) ∧ isTaggedScalar o = true ∧
    (lkUnbox o).toNat = n ∧ R m := by
  unfold LkNatMem at hm
  simp only [hle, ↓reduceIte] at hm
  rw [sep_pure_l, emp_sep] at hm
  obtain ⟨rfl, hR⟩ := hm
  have hsc := isTaggedScalar_lkBox (BitVec.ofNat 64 n)
  have hlt : n < 2 ^ 64 := by unfold lkMaxSmallNat at hle; omega
  have hbv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hunbox : (lkUnbox (lkBox (BitVec.ofNat 64 n))).toNat = n := by
    rw [lkBox_unbox_small _ (by rw [hbv]; exact hle), hbv]
  exact ⟨rfl, hsc, hunbox, hR⟩

private theorem lkNatMem_of_scalar {o : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ lkMaxSmallNat) (ho : o = lkBox (BitVec.ofNat 64 n)) (hR : R m) :
    (LkNatMem o n ⋆ R) m := by
  unfold LkNatMem; simp only [hle, ↓reduceIte]; rw [sep_pure_l, emp_sep]; exact ⟨ho, hR⟩

private theorem lkNatMem_mpz_props {o : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hgt : lkMaxSmallNat < n) (hm : (LkNatMem o n ⋆ R) m) :
    ∃ (e : LkHeapObj) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64)
      (limbs : List (BitVec 64)) (limbCap : Nat),
      isTaggedScalar o = false ∧
      e.pay = .mpz mpAlloc mpSize mpD limbs limbCap ∧
      e.pay.Wf e.hdr e.cap ∧
      mpD ≠ 0#64 ∧
      mpSize.toNat = limbs.length ∧
      limbs.length < lkMaxMpzLimbs ∧
      0 < limbs.length ∧
      limbs[limbs.length - 1]! ≠ 0#64 ∧
      limbsVal limbs = n ∧
      (e.atPtr o ⋆ R) m := by
  have hnot : ¬ n ≤ lkMaxSmallNat := by omega
  unfold LkNatMem at hm
  simp only [hnot, ↓reduceIte] at hm
  rw [sep_ex_l] at hm; obtain ⟨e, hm⟩ := hm
  rw [sep_ex_l] at hm; obtain ⟨mpAlloc, hm⟩ := hm
  rw [sep_ex_l] at hm; obtain ⟨mpSize, hm⟩ := hm
  rw [sep_ex_l] at hm; obtain ⟨mpD, hm⟩ := hm
  rw [sep_ex_l] at hm; obtain ⟨limbs, hm⟩ := hm
  rw [sep_ex_l] at hm; obtain ⟨limbCap, hm⟩ := hm
  repeat rw [sep_pure_l] at hm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hm
  exact ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem lkNatMem_of_mpz {o : BitVec 64} {n : Nat} {e : LkHeapObj}
    {mpAlloc mpSize : BitVec 32} {mpD : BitVec 64} {limbs : List (BitVec 64)} {limbCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hgt : lkMaxSmallNat < n) (hsc : isTaggedScalar o = false)
    (hpay : e.pay = .mpz mpAlloc mpSize mpD limbs limbCap) (hwf : e.pay.Wf e.hdr e.cap)
    (hmpD : mpD ≠ 0#64) (hsz : mpSize.toNat = limbs.length) (hlenMax : limbs.length < lkMaxMpzLimbs)
    (hpos : 0 < limbs.length) (htop : limbs[limbs.length - 1]! ≠ 0#64)
    (hval : limbsVal limbs = n) (hm : (e.atPtr o ⋆ R) m) :
    (LkNatMem o n ⋆ R) m := by
  have hnot : ¬ n ≤ lkMaxSmallNat := by omega
  unfold LkNatMem; simp only [hnot, ↓reduceIte]
  exact sep_mono (fun _ hf =>
    ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, hsc, hpay, hwf, hmpD, hsz, hlenMax, hpos, htop,
      hval, hf⟩) hm

private theorem region_split_array64 {p : BitVec 64} {n cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hge : n * 8 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = n ∧
      (array64 p xs ⋆ region (p + BitVec.ofNat 64 (n * 8)) (cap - n * 8) ⋆ R) m := by
  have hsplit : region p cap =
      (region p (8 * n) ⋆ region (p + BitVec.ofNat 64 (n * 8)) (cap - n * 8)) := by
    have h := region_split (a := p) (n1 := 8 * n) (n2 := cap - n * 8) (by omega)
    rw [show 8 * n + (cap - n * 8) = cap by omega, show 8 * n = n * 8 by omega] at h
    simpa only [show n * 8 = 8 * n by omega] using h
  rw [hsplit] at hm
  have hm0 : (region p (8 * n) ⋆
      (region (p + BitVec.ofNat 64 (n * 8)) (cap - n * 8) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hm1 : ((fun f => ∃ xs : List (BitVec 64), xs.length = n ∧ array64 p xs f) ⋆
      (region (p + BitVec.ofNat 64 (n * 8)) (cap - n * 8) ⋆ R)) m := by
    refine sep_mono (fun f hf => ?_) hm0
    obtain ⟨xs, hlen, hxs⟩ := region_to_array_bits (b := 8) p n (by omega) hf
    exact ⟨xs, hlen, by rwa [← array64_eq_array] at hxs⟩
  rw [sep_ex_l] at hm1
  obtain ⟨xs, hm1⟩ := hm1
  rw [sep_pure_l] at hm1
  exact ⟨xs, hm1.1, sep_cast hm1.2 (by ac_rfl)⟩

private theorem array64_shrink_prefix {p : BitVec 64} {xs : List (BitVec 64)} {k cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hle : k ≤ xs.length) (hge : xs.length * 8 ≤ cap)
    (hfit : cap ≤ 2 ^ 64)
    (hm : (array64 p xs ⋆ region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8) ⋆
      R) m) :
    (array64 p (xs.take k) ⋆ region (p + BitVec.ofNat 64 (k * 8)) (cap - k * 8) ⋆ R) m := by
  have htkLen : (xs.take k).length = k := List.length_take_of_le hle
  have hdpLen : (xs.drop k).length = xs.length - k := List.length_drop
  conv at hm =>
    arg 1; arg 1; rw [← List.take_append_drop k xs, array64_append, htkLen]
  have hm1 : (array64 (p + BitVec.ofNat 64 (8 * k)) (xs.drop k) ⋆
      (region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8) ⋆
       array64 p (xs.take k) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hm2 : (region (p + BitVec.ofNat 64 (8 * k)) (8 * (xs.length - k)) ⋆
      (region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8) ⋆
       array64 p (xs.take k) ⋆ R)) m :=
    sep_mono (P := array64 (p + BitVec.ofNat 64 (8 * k)) (xs.drop k))
      (P' := region (p + BitVec.ofNat 64 (8 * k)) (8 * (xs.length - k)))
      (fun _ hf => by
        have h0 := array64_to_region_len (xs.drop k) (by rw [hdpLen]; omega) hf
        rwa [hdpLen] at h0) hm1
  have haddrEq : p + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 (8 * (xs.length - k)) =
      p + BitVec.ofNat 64 (xs.length * 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * k + 8 * (xs.length - k) = xs.length * 8 by omega]
  have hmerge : region (p + BitVec.ofNat 64 (k * 8)) (cap - k * 8) =
      (region (p + BitVec.ofNat 64 (8 * k)) (8 * (xs.length - k)) ⋆
       region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8)) := by
    have h := region_split (a := p + BitVec.ofNat 64 (8 * k))
      (n1 := 8 * (xs.length - k)) (n2 := cap - xs.length * 8) (by omega)
    rw [show 8 * (xs.length - k) + (cap - xs.length * 8) = cap - k * 8 by omega,
      haddrEq] at h
    simpa only [Nat.mul_comm k 8] using h
  have hm3 : ((region (p + BitVec.ofNat 64 (8 * k)) (8 * (xs.length - k)) ⋆
      region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8)) ⋆
      (array64 p (xs.take k) ⋆ R)) m := sep_cast hm2 (by ac_rfl)
  rw [← hmerge] at hm3
  exact sep_cast hm3 (by ac_rfl)

private theorem lkNatOutMaybeOom_to_lkNatOut {rt : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {rm : LkRtMeta} {resVal : Nat} {p : BitVec 64} {F : Mem 64 → Prop}
    {m' : Mem 64}
    (hgt : lkMaxSmallNat < resVal)
    (h : LkNatOutMaybeOom rt regs live rm resVal p F m') :
    LkNatOut rt regs live rm resVal p F m' := by
  rcases h with h0 | hout
  · unfold LkNatOut; simp only [show ¬ resVal ≤ lkMaxSmallNat by omega, ↓reduceIte]
    exact Or.inl h0
  · exact hout

private theorem nat_land_le_small {a b : Nat} (ha : a ≤ lkMaxSmallNat) (hb : b ≤ lkMaxSmallNat) :
    Nat.land a b ≤ lkMaxSmallNat := by
  unfold lkMaxSmallNat at ha hb ⊢
  have h := (BitVec.ofNat 63 a &&& BitVec.ofNat 63 b).isLt
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  change Nat.land a b < 2 ^ 63 at h
  omega

private theorem nat_lor_le_small {a b : Nat} (ha : a ≤ lkMaxSmallNat) (hb : b ≤ lkMaxSmallNat) :
    Nat.lor a b ≤ lkMaxSmallNat := by
  unfold lkMaxSmallNat at ha hb ⊢
  have h := (BitVec.ofNat 63 a ||| BitVec.ofNat 63 b).isLt
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  change Nat.lor a b < 2 ^ 63 at h
  omega

private theorem nat_xor_le_small {a b : Nat} (ha : a ≤ lkMaxSmallNat) (hb : b ≤ lkMaxSmallNat) :
    Nat.xor a b ≤ lkMaxSmallNat := by
  unfold lkMaxSmallNat at ha hb ⊢
  have h := (BitVec.ofNat 63 a ^^^ BitVec.ofNat 63 b).isLt
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  change Nat.xor a b < 2 ^ 63 at h
  omega

private theorem nat_ge_pow_lor_left {a b k : Nat} (ha : 2 ^ k ≤ a) :
    2 ^ k ≤ Nat.lor a b := by
  have haNz : a ≠ 0 := by have := Nat.two_pow_pos k; omega
  have hleLog : k ≤ a.log2 := (Nat.le_log2 haNz).mpr ha
  have hlb : 2 ^ a.log2 ≤ a := (Nat.le_log2 haNz).mp (Nat.le_refl _)
  have hub : a < 2 ^ (a.log2 + 1) := (Nat.log2_lt haNz).mp (Nat.lt_succ_self _)
  have hdiv : a / 2 ^ a.log2 = 1 := by
    have hpow : 2 ^ (a.log2 + 1) = 2 * 2 ^ a.log2 := by rw [Nat.pow_succ']
    have hpos : 0 < 2 ^ a.log2 := Nat.two_pow_pos _
    have hge1 : 1 ≤ a / 2 ^ a.log2 := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hlb)
    have hlt2 : a / 2 ^ a.log2 < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    omega
  have htbA : a.testBit a.log2 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
  have htbOr : (Nat.lor a b).testBit a.log2 = true := by
    change (a ||| b).testBit a.log2 = true
    rw [Nat.testBit_or, htbA, Bool.true_or]
  have hgeLog : 2 ^ a.log2 ≤ Nat.lor a b :=
    Nat.le_of_not_lt fun hlt => by
      have hfalse := Nat.testBit_lt_two_pow hlt
      rw [htbOr] at hfalse; exact Bool.noConfusion hfalse
  exact Nat.le_trans (Nat.pow_le_pow_right Nat.two_pos hleLog) hgeLog

private theorem lkMaxSmallNat_lt_lor_left {a b : Nat} (ha : lkMaxSmallNat < a) :
    lkMaxSmallNat < Nat.lor a b := by
  unfold lkMaxSmallNat at ha ⊢
  have h := nat_ge_pow_lor_left (b := b) (k := 63) (by omega : 2 ^ 63 ≤ a)
  omega

private theorem lkMaxSmallNat_lt_lor_right {a b : Nat} (hb : lkMaxSmallNat < b) :
    lkMaxSmallNat < Nat.lor a b := by
  have hcomm : Nat.lor a b = Nat.lor b a := Nat.or_comm a b
  rw [hcomm]
  exact lkMaxSmallNat_lt_lor_left hb

private theorem limbsVal_shl_u64 (ua : BitVec 64) (ws bs : Nat) (hbs : bs < 64) :
    let lo : BitVec 64 := ua <<< bs
    let hi : BitVec 64 := if bs = 0 then 0#64 else ua >>> (64 - bs)
    limbsVal (List.replicate ws 0#64 ++ [lo, hi]) = ua.toNat <<< (64 * ws + bs) := by
  intro lo hi
  rw [limbsVal_append, limbsVal_replicate_zero, Nat.zero_add, List.length_replicate,
    limbsVal_cons, limbsVal_singleton]
  have hpair : lo.toNat + 2 ^ 64 * hi.toNat = ua.toNat * 2 ^ bs := by
    by_cases hbs0 : bs = 0
    · subst hbs0; simp [lo, hi]
    · have hbsPos : 0 < bs := Nat.pos_of_ne_zero hbs0
      have hlo : lo.toNat = (ua.toNat * 2 ^ bs) % 2 ^ 64 := by
        dsimp only [lo]; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hhi : hi.toNat = ua.toNat / 2 ^ (64 - bs) := by
        dsimp only [hi]; simp only [hbs0, ↓reduceIte, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ 64 = 2 ^ (64 - bs) * 2 ^ bs := by
        rw [← Nat.pow_add, show 64 - bs + bs = 64 by omega]
      have hdiv : (ua.toNat * 2 ^ bs) / 2 ^ 64 = ua.toNat / 2 ^ (64 - bs) := by
        rw [hpow, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos bs)]
      rw [hlo, hhi, ← hdiv, Nat.mod_add_div]
  rw [hpair, Nat.shiftLeft_eq, Nat.pow_add]
  ac_rfl

private theorem array64_merge_snoc_shrink {p : BitVec 64} {outXs' : List (BitVec 64)}
    {u : BitVec 64} {n tn cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : outXs'.length = n) (htn : tn ≤ n) (hcap : (n + 1) * 8 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (array64 p outXs' ⋆ array64 (p + BitVec.ofNat 64 (8 * n)) [u] ⋆
      region (p + BitVec.ofNat 64 ((n + 1) * 8)) (cap - (n + 1) * 8) ⋆ R) m) :
    (array64 p (outXs'.take tn) ⋆
      region (p + BitVec.ofNat 64 (tn * 8)) (cap - tn * 8) ⋆ R) m := by
  have happ : array64 p (outXs' ++ [u]) =
      (array64 p outXs' ⋆ array64 (p + BitVec.ofNat 64 (8 * n)) [u]) := by
    rw [array64_append, hlen]
  have hm1 : (array64 p (outXs' ++ [u]) ⋆
      region (p + BitVec.ofNat 64 ((outXs' ++ [u]).length * 8))
        (cap - (outXs' ++ [u]).length * 8) ⋆ R) m := by
    have hlenA : (outXs' ++ [u]).length = n + 1 := by simp [hlen]
    rw [hlenA, happ]
    exact sep_cast hm (by ac_rfl)
  have hm2 := array64_shrink_prefix (k := tn) (by simp [hlen]; omega)
    (by simp [hlen]; exact hcap) hfit hm1
  rwa [List.take_append_of_le_length (by omega)] at hm2

private theorem list_drop_eq_singleton_last {α : Type} {xs : List α} {n : Nat} {v : α}
    (hlen : xs.length = n + 1) :
    (xs.set n v).take n ++ [v] = xs.set n v ∧ ((xs.set n v).take n).length = n := by
  have hlt : n < (xs.set n v).length := by simp [hlen]
  have htake : (xs.set n v).take (n + 1) = xs.set n v :=
    List.take_of_length_le (by simp [hlen])
  have hsucc := List.take_succ_eq_append_getElem hlt
  rw [htake, List.getElem_set_self] at hsucc
  exact ⟨hsucc.symm, List.length_take_of_le (by simp [hlen])⟩

private theorem bv64_and_mask_both_scalar {a b : BitVec 64}
    (ha : isTaggedScalar a = true) (hb : isTaggedScalar b = true) :
    ((a &&& b) &&& 1#64) = 1#64 := by
  rw [BitVec.and_assoc, and_one_eq_one_of_scalar hb, and_one_eq_one_of_scalar ha]

private theorem bv64_and_mask_left_mpz {a b : BitVec 64} (ha : isTaggedScalar a = false) :
    ((a &&& b) &&& 1#64) = 0#64 := by
  rw [BitVec.and_comm a b, BitVec.and_assoc, and_one_eq_zero_of_not_scalar ha, BitVec.and_zero]

private theorem bv64_and_mask_right_mpz {a b : BitVec 64} (hb : isTaggedScalar b = false) :
    ((a &&& b) &&& 1#64) = 0#64 := by
  rw [BitVec.and_comm a b]
  exact bv64_and_mask_left_mpz hb

private theorem bv64_shl3_eq_mul8 {n : Nat} (hn : n * 8 < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< OfNat.ofNat 3) = BitVec.ofNat 64 (8 * n) := by
  change (BitVec.ofNat 64 n <<< (3 : BitVec 64)) = BitVec.ofNat 64 (8 * n)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mul_comm n 8]

private theorem limbsVal_singleton_take_scalar {ua : BitVec 64} {v : Nat} (hv : ua.toNat = v) :
    limbsVal ([ua].take (if v = 0 then 0 else 1)) = v := by
  by_cases h0 : v = 0
  · subst h0; simp
  · simp [h0, limbsVal, hv]

private theorem bw_n_min_l {op : BitVec 64} {na nb : Nat} (h0 : op = 0#64)
    (hna : na < 2 ^ 64) (hnb : nb < 2 ^ 64)
    (hlt : (BitVec.ofNat 64 na).toNat < (BitVec.ofNat 64 nb).toNat) :
    BitVec.ofNat 64 na = BitVec.ofNat 64 (if op = 0#64 then min na nb else max na nb) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hna, Nat.mod_eq_of_lt hnb] at hlt
  simp [h0, Nat.min_eq_left (Nat.le_of_lt hlt)]

private theorem bw_n_min_r {op : BitVec 64} {na nb : Nat} (h0 : op = 0#64)
    (hna : na < 2 ^ 64) (hnb : nb < 2 ^ 64)
    (hge : (BitVec.ofNat 64 nb).toNat ≤ (BitVec.ofNat 64 na).toNat) :
    BitVec.ofNat 64 nb = BitVec.ofNat 64 (if op = 0#64 then min na nb else max na nb) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hna, Nat.mod_eq_of_lt hnb] at hge
  simp [h0, Nat.min_eq_right hge]

private theorem bw_n_max_l {op : BitVec 64} {na nb : Nat} (h0 : op ≠ 0#64)
    (hna : na < 2 ^ 64) (hnb : nb < 2 ^ 64)
    (hgt : (BitVec.ofNat 64 nb).toNat < (BitVec.ofNat 64 na).toNat) :
    BitVec.ofNat 64 na = BitVec.ofNat 64 (if op = 0#64 then min na nb else max na nb) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hna, Nat.mod_eq_of_lt hnb] at hgt
  simp [h0, Nat.max_eq_left (Nat.le_of_lt hgt)]

private theorem bw_n_max_r {op : BitVec 64} {na nb : Nat} (h0 : op ≠ 0#64)
    (hna : na < 2 ^ 64) (hnb : nb < 2 ^ 64)
    (hle : (BitVec.ofNat 64 na).toNat ≤ (BitVec.ofNat 64 nb).toNat) :
    BitVec.ofNat 64 nb = BitVec.ofNat 64 (if op = 0#64 then min na nb else max na nb) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hna, Nat.mod_eq_of_lt hnb] at hle
  simp [h0, Nat.max_eq_right hle]

/-! ## 3. Bitwise Proofs (`lk_nat_bitwise_slow`, `lk_nat_land`, `lk_nat_lor`, `lk_nat_lxor`) -/

private theorem lk_nat_bitwise_slow_scalar_wp (Γ : Env)
    (rt op a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (aVal bVal : Nat) (R : Mem 64 → Prop)
    (hop : op = 0#64 ∨ op = 1#64 ∨ op = 2#64)
    (ha : aVal ≤ lkMaxSmallNat) (hb : bVal ≤ lkMaxSmallNat)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m)
    (hQ : ∀ p m', LkNatOutMaybeOom rt regs live rm (lkBwNatRes op aVal bVal) p
      (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m' → Q (p, ()) m') :
    Func.wp Γ lk_nat_bitwise_slow.body (rt, op, a, b, ()) m Q X := by
  obtain ⟨_, haSc, haUnbox, _⟩ := lkNatMem_scalar_props (o := a) ha
    (sep_cast hm (by ac_rfl) : (LkNatMem a aVal ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem b bVal ⋆ R)) m)
  obtain ⟨_, hbSc, hbUnbox, _⟩ := lkNatMem_scalar_props (o := b) hb
    (sep_cast hm (by ac_rfl) : (LkNatMem b bVal ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem a aVal ⋆ R)) m)
  have hsa : (a &&& 1#64) = 1#64 := and_one_eq_one_of_scalar haSc
  have hsb : (b &&& 1#64) = 1#64 := and_one_eq_one_of_scalar hbSc
  have hua : a >>> (1 : BitVec 64) = BitVec.ofNat 64 aVal :=
    bv64_shr1_eq_ofNat haUnbox (by unfold lkMaxSmallNat at ha; omega)
  have hub : b >>> (1 : BitVec 64) = BitVec.ofNat 64 bVal :=
    bv64_shr1_eq_ofNat hbUnbox (by unfold lkMaxSmallNat at hb; omega)
  have hltA : aVal < 2 ^ 64 := by unfold lkMaxSmallNat at ha; omega
  have hltB : bVal < 2 ^ 64 := by unfold lkMaxSmallNat at hb; omega
  dsimp only [Func.wp, lk_nat_bitwise_slow, lk_nat_bitwise_slow_body]
  rcases hop with rfl | rfl | rfl
  · have hle := nat_land_le_small ha hb
    sym =>
      fsteps
      ftactic =>
        refine Or.inr ?_
        unfold LkNatOut lkBwNatRes; simp only [hle, ↓reduceIte]
        have hbv : (a >>> (1 : BitVec 64)) &&& (b >>> (1 : BitVec 64)) =
            BitVec.ofNat 64 (Nat.land aVal bVal) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and, bv64_shr1_toNat haUnbox, bv64_shr1_toNat hbUnbox,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
          rfl
        refine ⟨by change (((a >>> (1 : BitVec 64)) &&& (b >>> (1 : BitVec 64))) <<<
            (1 : BitVec 64)) ||| 1#64 = _; rw [hbv]; exact lkBox_eq_shl1 _,
          regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
  · have hle := nat_lor_le_small ha hb
    sym =>
      fsteps
      ftactic =>
        refine Or.inr ?_
        unfold LkNatOut lkBwNatRes
        simp only [show (1#64 = 0#64) ↔ False by decide, hle, ↓reduceIte]
        have hbv : (a >>> (1 : BitVec 64)) ||| (b >>> (1 : BitVec 64)) =
            BitVec.ofNat 64 (Nat.lor aVal bVal) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_or, bv64_shr1_toNat haUnbox, bv64_shr1_toNat hbUnbox,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
          rfl
        refine ⟨by change (((a >>> (1 : BitVec 64)) ||| (b >>> (1 : BitVec 64))) <<<
            (1 : BitVec 64)) ||| 1#64 = _; rw [hbv]; exact lkBox_eq_shl1 _,
          regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
  · have hle := nat_xor_le_small ha hb
    sym =>
      fsteps
      ftactic =>
        refine Or.inr ?_
        unfold LkNatOut lkBwNatRes
        simp only [show (2#64 = 0#64) ↔ False by decide,
          show (2#64 = 1#64) ↔ False by decide, hle, ↓reduceIte]
        have hbv : (a >>> (1 : BitVec 64)) ^^^ (b >>> (1 : BitVec 64)) =
            BitVec.ofNat 64 (Nat.xor aVal bVal) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_xor, bv64_shr1_toNat haUnbox, bv64_shr1_toNat hbUnbox,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
          rfl
        refine ⟨by change (((a >>> (1 : BitVec 64)) ^^^ (b >>> (1 : BitVec 64))) <<<
            (1 : BitVec 64)) ||| 1#64 = _; rw [hbv]; exact lkBox_eq_shl1 _,
          regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩

private theorem lk_nat_bitwise_slow_sc_mpz_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hBitwise : Γ.Has "bn_bitwise" bnBitwiseSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt op a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (aVal bVal : Nat) (R : Mem 64 → Prop)
    (hop : op = 0#64 ∨ op = 1#64 ∨ op = 2#64)
    (ha : aVal ≤ lkMaxSmallNat) (hgtB : lkMaxSmallNat < bVal)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m)
    (hQ : ∀ p m', LkNatOutMaybeOom rt regs live rm (lkBwNatRes op aVal bVal) p
      (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m' → Q (p, ()) m') :
    Func.wp Γ lk_nat_bitwise_slow.body (rt, op, a, b, ()) m Q X := by
  obtain ⟨haEq, haSc, haUnbox, hmNoA⟩ := lkNatMem_scalar_props (o := a) ha
    (sep_cast hm (by ac_rfl) : (LkNatMem a aVal ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem b bVal ⋆ R)) m)
  obtain ⟨eB, maB, msB, mdB, lsB, lcB, hbSc, hpayB, hwfB, hmdB, hszB, hlenMaxB, hposB, htopB,
    hvalB, hmB⟩ := lkNatMem_mpz_props hgtB (sep_cast hmNoA (by ac_rfl) :
      (LkNatMem b bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
  have hsa : (a &&& 1#64) = 1#64 := and_one_eq_one_of_scalar haSc
  have hsb : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar hbSc
  have huaToNat : (a >>> (1 : BitVec 64)).toNat = aVal := bv64_shr1_toNat haUnbox
  have hnb64 : msB.setWidth 64 = BitVec.ofNat 64 lsB.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := msB.isLt; omega), hszB,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxB; omega)]
  let naNat : Nat := if aVal = 0 then 0 else 1
  let nbNat : Nat := lsB.length
  let nNat : Nat := if op = 0#64 then min naNat nbNat else max naNat nbNat
  have hnaLt64 : naNat < 2 ^ 64 := by dsimp [naNat]; split <;> decide
  have hnbLt64 : nbNat < 2 ^ 64 := by unfold lkMaxMpzLimbs at hlenMaxB; omega
  have hnMax : nNat < lkMaxMpzLimbs := by
    dsimp only [nNat, naNat, nbNat]; unfold lkMaxMpzLimbs at hlenMaxB ⊢
    split <;> split <;> omega
  have hnLt64 : nNat < 2 ^ 64 := by unfold lkMaxMpzLimbs at hnMax; omega
  have closeB : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
      (LeanObjHdr.bytesRep.atPtr b eB.hdr ⋆ cell (t := i32) (b + 8#64) maB ⋆
       cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆
       region (b + 24#64) (eB.cap - 24) ⋆ array64 mdB lsB ⋆
       region (mdB + BitVec.ofNat 64 (lsB.length * 8)) (lcB - lsB.length * 8) ⋆ G) m' →
      (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ G) m' := by
    intro G m' hm'
    refine sep_cast (lkNatMem_of_scalar ha haEq (R := LkNatMem b bVal ⋆ G)
      (lkNatMem_of_mpz hgtB hbSc hpayB hwfB hmdB hszB hlenMaxB hposB htopB hvalB (R := G) ?_))
      (by ac_rfl)
    unfold LkHeapObj.atPtr; rw [hpayB]; unfold LkObjPayload.atPtr
    simp only [hmdB, ↓reduceIte]; framecalc using hm'
  unfold LkHeapObj.atPtr at hmB; rw [hpayB] at hmB
  unfold LkObjPayload.atPtr at hmB; simp only [hmdB, ↓reduceIte] at hmB
  dsimp only [Func.wp, lk_nat_bitwise_slow, lk_nat_bitwise_slow_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 naNat ∧ mJ = m)
        (fun _ ⟨naBv, ⟨⟩⟩ mJ ⟨hnaEq, hmJ⟩ => ?_) (fun J hJ => ?_)
      · dsimp only at hnaEq; subst hnaEq; subst mJ
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group
              (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nbNat ∧ mJ = m)
              (fun _ ⟨nbBv, ⟨⟩⟩ mJ ⟨hnbEq, hmJ⟩ => ?_) (fun J2 hJ2 => ?_)
            · dsimp only at hnbEq; subst hnbEq; subst mJ
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group
                    (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nNat ∧ mJ = m)
                    (fun _ ⟨nBv, ⟨⟩⟩ mJ ⟨hnEq, hmJ⟩ => ?_) (fun J3 hJ3 => ?_)
                  · dsimp only at hnEq; subst hnEq; subst mJ
                    by_cases hn0 : nNat = 0
                    · have hbv0 : BitVec.ofNat 64 nNat = 0#64 := by simp [hn0]
                      have hres0 : lkBwNatRes op aVal bVal = 0 := by
                        dsimp only [nNat, naNat, nbNat] at hn0
                        unfold lkBwNatRes
                        by_cases hop0 : op = 0#64
                        · simp only [hop0, ↓reduceIte] at hn0 ⊢
                          by_cases ha0 : aVal = 0
                          · subst ha0; simp
                          · simp only [ha0, ↓reduceIte] at hn0; omega
                        · simp only [hop0, ↓reduceIte] at hn0; omega
                      sym =>
                        fsteps
                        ftactic =>
                          refine Or.inr ?_
                          unfold LkNatOut; rw [hres0]
                          simp only [show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; decide,
                            ↓reduceIte]
                          exact ⟨lkBox_zero_eq_one.symm, regs, sameRegionsGeom_refl regs,
                            sep_cast hm (by ac_rfl)⟩
                    · have hnNe0 : BitVec.ofNat 64 nNat ≠ 0#64 := fun hz => hn0 (by
                        have h1 := congrArg BitVec.toNat hz
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64] at h1; exact h1)
                      have hnNotGe : ¬ (0x0FFFFFFF : Nat) ≤ (BitVec.ofNat 64 nNat).toNat := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]
                        unfold lkMaxMpzLimbs at hnMax; omega
                      have hn1ToNat : (BitVec.ofNat 64 nNat + 1#64).toNat = nNat + 1 := by
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
                          show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hnMax; omega)]
                      have hshl3 : ((BitVec.ofNat 64 nNat + 1#64) <<< (3 : BitVec 64)).toNat =
                          (nNat + 1) * 8 := by
                        rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hn1ToNat,
                          show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
                          show (2 : Nat) ^ 3 = 8 from rfl,
                          Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hnMax; omega)]
                      sym =>
                        fsteps
                        ftactic =>
                          refine wp_call_spec hMalloc ?_
                          dsimp only [vals, Arg.val]
                          refine ⟨regs, live,
                            lkRtMetaMem rt rm ⋆ LeanObjHdr.bytesRep.atPtr b eB.hdr ⋆
                            cell (t := i32) (b + 8#64) maB ⋆ cell (t := i32) (b + 12#64) msB ⋆
                            cell64 (b + 16#64) mdB ⋆ region (b + 24#64) (eB.cap - 24) ⋆
                            array64 mdB lsB ⋆
                            region (mdB + BitVec.ofNat 64 (lsB.length * 8))
                              (lcB - lsB.length * 8) ⋆ R,
                            by framecalc using hmB, ?_⟩
                          rintro lp m1 (⟨rfl, _, hm1⟩ |
                            ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit,
                              hlpNone, hm1⟩)
                          · sym =>
                              fsteps
                              ftactic =>
                                refine Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, ?_⟩
                                have h1 := closeB (m' := m1)
                                  (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                                  (by framecalc using hm1)
                                exact sep_cast h1 (by ac_rfl)
                          · change ((BitVec.ofNat 64 nNat + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap
                              at hlcapGe
                            rw [hshl3] at hlcapGe
                            have hlcapLe : lcap ≤ 2 ^ 64 := by omega
                            obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
                                (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                                 lkRtMetaMem rt rm ⋆ LeanObjHdr.bytesRep.atPtr b eB.hdr ⋆
                                 cell (t := i32) (b + 8#64) maB ⋆ cell (t := i32) (b + 12#64) msB ⋆
                                 region (b + 24#64) (eB.cap - 24) ⋆
                                 region (mdB + BitVec.ofNat 64 (lsB.length * 8))
                                   (lcB - lsB.length * 8) ⋆ R) := ⟨_, rfl⟩
                            have hm1r : (region lp lcap ⋆
                                (cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆ Rest)) m1 := by
                              rw [hRestEq]; framecalc using hm1
                            clear hm1 hmB
                            obtain ⟨dstXs, hdstLen, hm1a⟩ :=
                              region_split_array64 (p := lp) (n := nNat + 1) (cap := lcap)
                                (R := cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆ Rest)
                                hlcapGe hlcapLe hm1r
                            clear hm1r
                            have hfitN : (nNat + 1) * 8 < 2 ^ 64 := by
                              unfold lkMaxMpzLimbs at hnMax; omega
                            have hnIdx : (BitVec.ofNat 64 nNat * 8#64).toNat / 8 = nNat := by
                              rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
                                show (8#64 : BitVec 64).toNat = 8 from rfl,
                                Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                            have hnLtDst : (BitVec.ofNat 64 nNat * 8#64).toNat / 8 <
                                dstXs.length := by omega
                            sym =>
                              fsteps
                              ftactic =>
                                rename_i m2 pk2 hpk2 _ hm2
                                let uaBv : BitVec 64 := a >>> (1 : BitVec 64)
                                have hpk2Eq : pk2 = dstXs.set nNat uaBv := by
                                  rw [hpk2]; rfl
                                rw [hpk2Eq] at hm2
                                obtain ⟨hsnoc, houtLen0⟩ :=
                                  list_drop_eq_singleton_last (v := uaBv) hdstLen
                                let outXs0 := (dstXs.set nNat uaBv).take nNat
                                have hsplitOut : array64 lp (dstXs.set nNat uaBv) =
                                    (array64 lp outXs0 ⋆
                                     array64 (lp + BitVec.ofNat 64 (8 * nNat)) [uaBv]) := by
                                  rw [← hsnoc, array64_append, houtLen0]
                                rw [hsplitOut] at hm2
                                have haptr : lp + (BitVec.ofNat 64 nNat <<< OfNat.ofNat 3) =
                                    lp + BitVec.ofNat 64 (8 * nNat) := by
                                  rw [bv64_shl3_eq_mul8 (by omega)]
                                refine wp_call_spec hBitwise ?_
                                dsimp only [vals, Arg.val]
                                have hnaBvNat : (BitVec.ofNat 64 naNat).toNat = naNat := by
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnaLt64]
                                have hnbBvNat : (BitVec.ofNat 64 nbNat).toNat = nbNat := by
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnbLt64]
                                refine ⟨[uaBv], lsB, outXs0,
                                  region (lp + BitVec.ofNat 64 ((nNat + 1) * 8))
                                    (lcap - (nNat + 1) * 8) ⋆
                                  cell64 (b + 16#64) mdB ⋆ Rest,
                                  hop,
                                  by rw [hnaBvNat]; dsimp [naNat]; split <;> decide,
                                  by rw [hnbBvNat]; exact Nat.le_refl _,
                                  by rw [hnaBvNat, hnbBvNat, houtLen0]; exact Nat.le_refl _,
                                  by rw [haptr]; framecalc using hm2, ?_⟩
                                intro outXs' m3 houtLen' htnLe hvalOut hm3
                                have haTake : limbsVal ([uaBv].take
                                    (BitVec.ofNat 64 naNat).toNat) = aVal := by
                                  rw [hnaBvNat]; exact limbsVal_singleton_take_scalar huaToNat
                                have hbTake : limbsVal (lsB.take
                                    (BitVec.ofNat 64 nbNat).toNat) = bVal := by
                                  rw [hnbBvNat, List.take_length]; exact hvalB
                                have hresEq : (if op = 0#64 then
                                      (limbsVal ([uaBv].take (BitVec.ofNat 64 naNat).toNat)).land
                                        (limbsVal (lsB.take (BitVec.ofNat 64 nbNat).toNat))
                                    else if op = 1#64 then
                                      (limbsVal ([uaBv].take (BitVec.ofNat 64 naNat).toNat)).lor
                                        (limbsVal (lsB.take (BitVec.ofNat 64 nbNat).toNat))
                                    else
                                      (limbsVal ([uaBv].take (BitVec.ofNat 64 naNat).toNat)).xor
                                        (limbsVal (lsB.take (BitVec.ofNat 64 nbNat).toNat))) =
                                    lkBwNatRes op aVal bVal := by
                                  rw [haTake, hbTake]; rfl
                                rw [hresEq] at htnLe hvalOut ⊢
                                let tn := limbLenNat (lkBwNatRes op aVal bVal)
                                have htnLeN : tn ≤ nNat := by rw [houtLen0] at htnLe; exact htnLe
                                have htnLt64 : tn < 2 ^ 64 := by omega
                                have hm3Shr := array64_merge_snoc_shrink (p := lp) (u := uaBv)
                                  (outXs' := outXs') (n := nNat) (tn := tn) (cap := lcap)
                                  (R := array64 mdB lsB ⋆ cell64 (b + 16#64) mdB ⋆ Rest) (m := m3)
                                  (houtLen'.trans houtLen0) htnLeN hlcapGe hlcapLe
                                  (by rw [haptr] at hm3; framecalc using hm3)
                                rw [hRestEq] at hm3Shr
                                have hm3Closed : (MultiHeapInv rt regs1
                                    (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                                    array64 lp (outXs'.take tn) ⋆
                                    region (lp + BitVec.ofNat 64 ((outXs'.take tn).length * 8))
                                      (lcap - (outXs'.take tn).length * 8) ⋆
                                    (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R)) m3 := by
                                  have htkLen : (outXs'.take tn).length = tn :=
                                    List.length_take_of_le (by omega)
                                  have h1 := closeB (m' := m3)
                                    (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                                      lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                                      region (lp + BitVec.ofNat 64 (tn * 8)) (lcap - tn * 8) ⋆ R)
                                    (by framecalc using hm3Shr)
                                  rw [htkLen]; framecalc using h1
                                refine wp_call_spec hFinish ?_
                                dsimp only [vals, Arg.val]
                                have htkLen : (outXs'.take tn).length = tn :=
                                  List.length_take_of_le (by omega)
                                refine ⟨regs, regs1, live, rm, outXs'.take tn, lcap,
                                  lkBwNatRes op aVal bVal, LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R,
                                  hgeom1, hlpNe, hlpMod, hlpNone,
                                  by rw [htkLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64],
                                  by rw [htkLen]; omega,
                                  by rw [htkLen]; omega, hlcapLe, hvalOut, hm3Closed, ?_⟩
                                intro p m' hout; dsimp only [wp]; exact hQ p m' (Or.inr hout)
                  · sym =>
                      fsteps
                      all_goals
                        ftactic =>
                          dsimp only [nNat]
                          first
                          | exact ⟨bw_n_min_l (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                          | exact ⟨bw_n_min_r (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                          | exact ⟨bw_n_max_l (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                          | exact ⟨bw_n_max_r (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
            · sym =>
                fsteps
                ftactic => exact ⟨hnb64, rfl⟩
      · sym =>
          fsteps
          · ftactic =>
              have ha0 : aVal = 0 := by
                have h0 : (a >>> (1 : BitVec 64)) = 0#64 := by assumption
                have := congrArg BitVec.toNat h0; rw [huaToNat] at this; exact this
              exact ⟨by simp [naNat, ha0], rfl⟩
          · ftactic =>
              have haNe : aVal ≠ 0 := fun hz => by
                have hne : (a >>> (1 : BitVec 64)) ≠ 0#64 := by assumption
                exact hne (BitVec.eq_of_toNat_eq (by rw [huaToNat, hz]; rfl))
              exact ⟨by simp [naNat, haNe], rfl⟩

private theorem lk_nat_bitwise_slow_mpz_sc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hBitwise : Γ.Has "bn_bitwise" bnBitwiseSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt op a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (aVal bVal : Nat) (R : Mem 64 → Prop)
    (hop : op = 0#64 ∨ op = 1#64 ∨ op = 2#64)
    (hgtA : lkMaxSmallNat < aVal) (hb : bVal ≤ lkMaxSmallNat)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m)
    (hQ : ∀ p m', LkNatOutMaybeOom rt regs live rm (lkBwNatRes op aVal bVal) p
      (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m' → Q (p, ()) m') :
    Func.wp Γ lk_nat_bitwise_slow.body (rt, op, a, b, ()) m Q X := by
  obtain ⟨hbEq, hbSc, hbUnbox, hmNoB⟩ := lkNatMem_scalar_props (o := b) hb
    (sep_cast hm (by ac_rfl) : (LkNatMem b bVal ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem a aVal ⋆ R)) m)
  obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hszA, hlenMaxA, hposA, htopA,
    hvalA, hmA⟩ := lkNatMem_mpz_props hgtA (sep_cast hmNoB (by ac_rfl) :
      (LkNatMem a aVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
  have hsa : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
  have hsb : (b &&& 1#64) = 1#64 := and_one_eq_one_of_scalar hbSc
  have hubToNat : (b >>> (1 : BitVec 64)).toNat = bVal := bv64_shr1_toNat hbUnbox
  have hna64 : msA.setWidth 64 = BitVec.ofNat 64 lsA.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  let naNat : Nat := lsA.length
  let nbNat : Nat := if bVal = 0 then 0 else 1
  let nNat : Nat := if op = 0#64 then min naNat nbNat else max naNat nbNat
  have hnaLt64 : naNat < 2 ^ 64 := by unfold lkMaxMpzLimbs at hlenMaxA; omega
  have hnbLt64 : nbNat < 2 ^ 64 := by dsimp [nbNat]; split <;> decide
  have hnMax : nNat < lkMaxMpzLimbs := by
    dsimp only [nNat, naNat, nbNat]; unfold lkMaxMpzLimbs at hlenMaxA ⊢
    split <;> split <;> omega
  have hnLt64 : nNat < 2 ^ 64 := by unfold lkMaxMpzLimbs at hnMax; omega
  have closeA : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
      (LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
       cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
       region (a + 24#64) (eA.cap - 24) ⋆ array64 mdA lsA ⋆
       region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆ G) m' →
      (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ G) m' := by
    intro G m' hm'
    refine sep_cast (lkNatMem_of_scalar hb hbEq (R := LkNatMem a aVal ⋆ G)
      (lkNatMem_of_mpz hgtA haSc hpayA hwfA hmdA hszA hlenMaxA hposA htopA hvalA (R := G) ?_))
      (by ac_rfl)
    unfold LkHeapObj.atPtr; rw [hpayA]; unfold LkObjPayload.atPtr
    simp only [hmdA, ↓reduceIte]; framecalc using hm'
  unfold LkHeapObj.atPtr at hmA; rw [hpayA] at hmA
  unfold LkObjPayload.atPtr at hmA; simp only [hmdA, ↓reduceIte] at hmA
  dsimp only [Func.wp, lk_nat_bitwise_slow, lk_nat_bitwise_slow_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 naNat ∧ mJ = m)
        (fun _ ⟨naBv, ⟨⟩⟩ mJ ⟨hnaEq, hmJ⟩ => ?_) (fun J hJ => ?_)
      · dsimp only at hnaEq; subst hnaEq; subst mJ
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group
              (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nbNat ∧ mJ = m)
              (fun _ ⟨nbBv, ⟨⟩⟩ mJ ⟨hnbEq, hmJ⟩ => ?_) (fun J2 hJ2 => ?_)
            · dsimp only at hnbEq; subst hnbEq; subst mJ
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group
                    (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nNat ∧ mJ = m)
                    (fun _ ⟨nBv, ⟨⟩⟩ mJ ⟨hnEq, hmJ⟩ => ?_) (fun J3 hJ3 => ?_)
                  · dsimp only at hnEq; subst hnEq; subst mJ
                    by_cases hn0 : nNat = 0
                    · have hbv0 : BitVec.ofNat 64 nNat = 0#64 := by simp [hn0]
                      have hres0 : lkBwNatRes op aVal bVal = 0 := by
                        dsimp only [nNat, naNat, nbNat] at hn0
                        unfold lkBwNatRes
                        by_cases hop0 : op = 0#64
                        · simp only [hop0, ↓reduceIte] at hn0 ⊢
                          by_cases hb0 : bVal = 0
                          · subst hb0; simp
                          · simp only [hb0, ↓reduceIte] at hn0; omega
                        · simp only [hop0, ↓reduceIte] at hn0; omega
                      sym =>
                        fsteps
                        ftactic =>
                          refine Or.inr ?_
                          unfold LkNatOut; rw [hres0]
                          simp only [show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; decide,
                            ↓reduceIte]
                          exact ⟨lkBox_zero_eq_one.symm, regs, sameRegionsGeom_refl regs,
                            sep_cast hm (by ac_rfl)⟩
                    · have hnNe0 : BitVec.ofNat 64 nNat ≠ 0#64 := fun hz => hn0 (by
                        have h1 := congrArg BitVec.toNat hz
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64] at h1; exact h1)
                      have hnNotGe : ¬ (0x0FFFFFFF : Nat) ≤ (BitVec.ofNat 64 nNat).toNat := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]
                        unfold lkMaxMpzLimbs at hnMax; omega
                      have hn1ToNat : (BitVec.ofNat 64 nNat + 1#64).toNat = nNat + 1 := by
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
                          show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hnMax; omega)]
                      have hshl3 : ((BitVec.ofNat 64 nNat + 1#64) <<< (3 : BitVec 64)).toNat =
                          (nNat + 1) * 8 := by
                        rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hn1ToNat,
                          show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
                          show (2 : Nat) ^ 3 = 8 from rfl,
                          Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hnMax; omega)]
                      sym =>
                        fsteps
                        ftactic =>
                          refine wp_call_spec hMalloc ?_
                          dsimp only [vals, Arg.val]
                          refine ⟨regs, live,
                            lkRtMetaMem rt rm ⋆ LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆
                            cell (t := i32) (a + 8#64) maA ⋆ cell (t := i32) (a + 12#64) msA ⋆
                            cell64 (a + 16#64) mdA ⋆ region (a + 24#64) (eA.cap - 24) ⋆
                            array64 mdA lsA ⋆
                            region (mdA + BitVec.ofNat 64 (lsA.length * 8))
                              (lcA - lsA.length * 8) ⋆ R,
                            by framecalc using hmA, ?_⟩
                          rintro lp m1 (⟨rfl, _, hm1⟩ |
                            ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit,
                              hlpNone, hm1⟩)
                          · sym =>
                              fsteps
                              ftactic =>
                                refine Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, ?_⟩
                                have h1 := closeA (m' := m1)
                                  (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                                  (by framecalc using hm1)
                                exact sep_cast h1 (by ac_rfl)
                          · change ((BitVec.ofNat 64 nNat + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap
                              at hlcapGe
                            rw [hshl3] at hlcapGe
                            have hlcapLe : lcap ≤ 2 ^ 64 := by omega
                            obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
                                (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                                 lkRtMetaMem rt rm ⋆ LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆
                                 cell (t := i32) (a + 8#64) maA ⋆ cell (t := i32) (a + 12#64) msA ⋆
                                 region (a + 24#64) (eA.cap - 24) ⋆
                                 region (mdA + BitVec.ofNat 64 (lsA.length * 8))
                                   (lcA - lsA.length * 8) ⋆ R) := ⟨_, rfl⟩
                            have hm1r : (region lp lcap ⋆
                                (cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest)) m1 := by
                              rw [hRestEq]; framecalc using hm1
                            clear hm1 hmA
                            obtain ⟨dstXs, hdstLen, hm1a⟩ :=
                              region_split_array64 (p := lp) (n := nNat + 1) (cap := lcap)
                                (R := cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest)
                                hlcapGe hlcapLe hm1r
                            clear hm1r
                            have hfitN : (nNat + 1) * 8 < 2 ^ 64 := by
                              unfold lkMaxMpzLimbs at hnMax; omega
                            have hnIdx : (BitVec.ofNat 64 nNat * 8#64).toNat / 8 = nNat := by
                              rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
                                show (8#64 : BitVec 64).toNat = 8 from rfl,
                                Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                            have hnLtDst : (BitVec.ofNat 64 nNat * 8#64).toNat / 8 <
                                dstXs.length := by omega
                            sym =>
                              fsteps
                              ftactic =>
                                rename_i m2 pk2 hpk2 _ hm2
                                let ubBv : BitVec 64 := b >>> (1 : BitVec 64)
                                have hpk2Eq : pk2 = dstXs.set nNat ubBv := by rw [hpk2]; rfl
                                rw [hpk2Eq] at hm2
                                obtain ⟨hsnoc, houtLen0⟩ :=
                                  list_drop_eq_singleton_last (v := ubBv) hdstLen
                                let outXs0 := (dstXs.set nNat ubBv).take nNat
                                have hsplitOut : array64 lp (dstXs.set nNat ubBv) =
                                    (array64 lp outXs0 ⋆
                                     array64 (lp + BitVec.ofNat 64 (8 * nNat)) [ubBv]) := by
                                  rw [← hsnoc, array64_append, houtLen0]
                                rw [hsplitOut] at hm2
                                have hbptr : lp + (BitVec.ofNat 64 nNat <<< OfNat.ofNat 3) =
                                    lp + BitVec.ofNat 64 (8 * nNat) := by
                                  rw [bv64_shl3_eq_mul8 (by omega)]
                                refine wp_call_spec hBitwise ?_
                                dsimp only [vals, Arg.val]
                                have hnaBvNat : (BitVec.ofNat 64 naNat).toNat = naNat := by
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnaLt64]
                                have hnbBvNat : (BitVec.ofNat 64 nbNat).toNat = nbNat := by
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnbLt64]
                                refine ⟨lsA, [ubBv], outXs0,
                                  region (lp + BitVec.ofNat 64 ((nNat + 1) * 8))
                                    (lcap - (nNat + 1) * 8) ⋆
                                  cell64 (a + 16#64) mdA ⋆ Rest,
                                  hop,
                                  by rw [hnaBvNat]; exact Nat.le_refl _,
                                  by rw [hnbBvNat]; dsimp [nbNat]; split <;> decide,
                                  by rw [hnaBvNat, hnbBvNat, houtLen0]; exact Nat.le_refl _,
                                  by rw [hbptr]; framecalc using hm2, ?_⟩
                                intro outXs' m3 houtLen' htnLe hvalOut hm3
                                have haTake : limbsVal (lsA.take
                                    (BitVec.ofNat 64 naNat).toNat) = aVal := by
                                  rw [hnaBvNat, List.take_length]; exact hvalA
                                have hbTake : limbsVal ([ubBv].take
                                    (BitVec.ofNat 64 nbNat).toNat) = bVal := by
                                  rw [hnbBvNat]; exact limbsVal_singleton_take_scalar hubToNat
                                have hresEq : (if op = 0#64 then
                                      (limbsVal (lsA.take (BitVec.ofNat 64 naNat).toNat)).land
                                        (limbsVal ([ubBv].take (BitVec.ofNat 64 nbNat).toNat))
                                    else if op = 1#64 then
                                      (limbsVal (lsA.take (BitVec.ofNat 64 naNat).toNat)).lor
                                        (limbsVal ([ubBv].take (BitVec.ofNat 64 nbNat).toNat))
                                    else
                                      (limbsVal (lsA.take (BitVec.ofNat 64 naNat).toNat)).xor
                                        (limbsVal ([ubBv].take (BitVec.ofNat 64 nbNat).toNat))) =
                                    lkBwNatRes op aVal bVal := by
                                  rw [haTake, hbTake]; rfl
                                rw [hresEq] at htnLe hvalOut ⊢
                                let tn := limbLenNat (lkBwNatRes op aVal bVal)
                                have htnLeN : tn ≤ nNat := by rw [houtLen0] at htnLe; exact htnLe
                                have htnLt64 : tn < 2 ^ 64 := by omega
                                have hm3Shr := array64_merge_snoc_shrink (p := lp) (u := ubBv)
                                  (outXs' := outXs') (n := nNat) (tn := tn) (cap := lcap)
                                  (R := array64 mdA lsA ⋆ cell64 (a + 16#64) mdA ⋆ Rest) (m := m3)
                                  (houtLen'.trans houtLen0) htnLeN hlcapGe hlcapLe
                                  (by rw [hbptr] at hm3; framecalc using hm3)
                                rw [hRestEq] at hm3Shr
                                have hm3Closed : (MultiHeapInv rt regs1
                                    (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                                    array64 lp (outXs'.take tn) ⋆
                                    region (lp + BitVec.ofNat 64 ((outXs'.take tn).length * 8))
                                      (lcap - (outXs'.take tn).length * 8) ⋆
                                    (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R)) m3 := by
                                  have htkLen : (outXs'.take tn).length = tn :=
                                    List.length_take_of_le (by omega)
                                  have h1 := closeA (m' := m3)
                                    (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                                      lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                                      region (lp + BitVec.ofNat 64 (tn * 8)) (lcap - tn * 8) ⋆ R)
                                    (by framecalc using hm3Shr)
                                  rw [htkLen]; framecalc using h1
                                refine wp_call_spec hFinish ?_
                                dsimp only [vals, Arg.val]
                                have htkLen : (outXs'.take tn).length = tn :=
                                  List.length_take_of_le (by omega)
                                refine ⟨regs, regs1, live, rm, outXs'.take tn, lcap,
                                  lkBwNatRes op aVal bVal, LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R,
                                  hgeom1, hlpNe, hlpMod, hlpNone,
                                  by rw [htkLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64],
                                  by rw [htkLen]; omega,
                                  by rw [htkLen]; omega, hlcapLe, hvalOut, hm3Closed, ?_⟩
                                intro p m' hout; dsimp only [wp]; exact hQ p m' (Or.inr hout)
                  · sym =>
                      fsteps
                      all_goals
                        ftactic =>
                          dsimp only [nNat]
                          first
                          | exact ⟨bw_n_min_l (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                          | exact ⟨bw_n_min_r (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                          | exact ⟨bw_n_max_l (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                          | exact ⟨bw_n_max_r (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
            · sym =>
                fsteps
                · ftactic =>
                    have hb0 : bVal = 0 := by
                      have h0 : (b >>> (1 : BitVec 64)) = 0#64 := by assumption
                      have := congrArg BitVec.toNat h0; rw [hubToNat] at this; exact this
                    exact ⟨by simp [nbNat, hb0], rfl⟩
                · ftactic =>
                    have hbNe : bVal ≠ 0 := fun hz => by
                      have hne : (b >>> (1 : BitVec 64)) ≠ 0#64 := by assumption
                      exact hne (BitVec.eq_of_toNat_eq (by rw [hubToNat, hz]; rfl))
                    exact ⟨by simp [nbNat, hbNe], rfl⟩
      · sym =>
          fsteps
          ftactic => exact ⟨hna64, rfl⟩

private theorem lk_nat_bitwise_slow_mpz_mpz_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hBitwise : Γ.Has "bn_bitwise" bnBitwiseSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt op a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (aVal bVal : Nat) (R : Mem 64 → Prop)
    (hop : op = 0#64 ∨ op = 1#64 ∨ op = 2#64)
    (hgtA : lkMaxSmallNat < aVal) (hgtB : lkMaxSmallNat < bVal)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m)
    (hQ : ∀ p m', LkNatOutMaybeOom rt regs live rm (lkBwNatRes op aVal bVal) p
      (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m' → Q (p, ()) m') :
    Func.wp Γ lk_nat_bitwise_slow.body (rt, op, a, b, ()) m Q X := by
  obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hszA, hlenMaxA, hposA, htopA,
    hvalA, hmA⟩ := lkNatMem_mpz_props hgtA (sep_cast hm (by ac_rfl) :
      (LkNatMem a aVal ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem b bVal ⋆ R)) m)
  obtain ⟨eB, maB, msB, mdB, lsB, lcB, hbSc, hpayB, hwfB, hmdB, hszB, hlenMaxB, hposB, htopB,
    hvalB, hmAB⟩ := lkNatMem_mpz_props hgtB (sep_cast hmA (by ac_rfl) :
      (LkNatMem b bVal ⋆
        (eA.atPtr a ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
  have hsa : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
  have hsb : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar hbSc
  have hna64 : msA.setWidth 64 = BitVec.ofNat 64 lsA.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have hnb64 : msB.setWidth 64 = BitVec.ofNat 64 lsB.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := msB.isLt; omega), hszB,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxB; omega)]
  let naNat : Nat := lsA.length
  let nbNat : Nat := lsB.length
  let nNat : Nat := if op = 0#64 then min naNat nbNat else max naNat nbNat
  have hnaLt64 : naNat < 2 ^ 64 := by unfold lkMaxMpzLimbs at hlenMaxA; omega
  have hnbLt64 : nbNat < 2 ^ 64 := by unfold lkMaxMpzLimbs at hlenMaxB; omega
  have hnPos : 0 < nNat := by dsimp only [nNat, naNat, nbNat]; split <;> omega
  have hnMax : nNat < lkMaxMpzLimbs := by
    dsimp only [nNat, naNat, nbNat]; unfold lkMaxMpzLimbs at hlenMaxA hlenMaxB ⊢
    split <;> omega
  have hnLt64 : nNat < 2 ^ 64 := by unfold lkMaxMpzLimbs at hnMax; omega
  have hnNe0 : BitVec.ofNat 64 nNat ≠ 0#64 := fun hz => by
    have h1 := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64] at h1
    change nNat = 0 at h1; omega
  have hnNotGe : ¬ (0x0FFFFFFF : Nat) ≤ (BitVec.ofNat 64 nNat).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]
    unfold lkMaxMpzLimbs at hnMax; omega
  have hshl3 : (BitVec.ofNat 64 nNat <<< (3 : BitVec 64)).toNat = nNat * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hnLt64, show ((3 : BitVec 64)).toNat = 3 from rfl,
      Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hnMax; omega)]
  have closeAB : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
      (LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
       cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
       region (a + 24#64) (eA.cap - 24) ⋆ array64 mdA lsA ⋆
       region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆
       LeanObjHdr.bytesRep.atPtr b eB.hdr ⋆ cell (t := i32) (b + 8#64) maB ⋆
       cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆
       region (b + 24#64) (eB.cap - 24) ⋆ array64 mdB lsB ⋆
       region (mdB + BitVec.ofNat 64 (lsB.length * 8)) (lcB - lsB.length * 8) ⋆ G) m' →
      (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ G) m' := by
    intro G m' hm'
    have h1 : (eA.atPtr a ⋆ (eB.atPtr b ⋆ G)) m' := by
      unfold LkHeapObj.atPtr; rw [hpayA, hpayB]; unfold LkObjPayload.atPtr
      simp only [hmdA, hmdB, ↓reduceIte]; framecalc using hm'
    have h2 := lkNatMem_of_mpz hgtB hbSc hpayB hwfB hmdB hszB hlenMaxB hposB htopB hvalB
      (sep_cast h1 (by ac_rfl) : (eB.atPtr b ⋆ (eA.atPtr a ⋆ G)) m')
    have h3 := lkNatMem_of_mpz hgtA haSc hpayA hwfA hmdA hszA hlenMaxA hposA htopA hvalA
      (sep_cast h2 (by ac_rfl) : (eA.atPtr a ⋆ (LkNatMem b bVal ⋆ G)) m')
    exact sep_cast h3 (by ac_rfl)
  unfold LkHeapObj.atPtr at hmAB; rw [hpayA, hpayB] at hmAB
  unfold LkObjPayload.atPtr at hmAB; simp only [hmdA, hmdB, ↓reduceIte] at hmAB
  dsimp only [Func.wp, lk_nat_bitwise_slow, lk_nat_bitwise_slow_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 naNat ∧ mJ = m)
        (fun _ ⟨naBv, ⟨⟩⟩ mJ ⟨hnaEq, hmJ⟩ => ?_) (fun J hJ => ?_)
      · dsimp only at hnaEq; subst hnaEq; subst mJ
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group
              (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nbNat ∧ mJ = m)
              (fun _ ⟨nbBv, ⟨⟩⟩ mJ ⟨hnbEq, hmJ⟩ => ?_) (fun J2 hJ2 => ?_)
            · dsimp only at hnbEq; subst hnbEq; subst mJ
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group
                    (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nNat ∧ mJ = m)
                    (fun _ ⟨nBv, ⟨⟩⟩ mJ ⟨hnEq, hmJ⟩ => ?_) (fun J3 hJ3 => ?_)
                  · dsimp only at hnEq; subst hnEq; subst mJ
                    sym =>
                      fsteps
                      ftactic =>
                        refine wp_call_spec hMalloc ?_
                        dsimp only [vals, Arg.val]
                        refine ⟨regs, live,
                          lkRtMetaMem rt rm ⋆ LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆
                          cell (t := i32) (a + 8#64) maA ⋆ cell (t := i32) (a + 12#64) msA ⋆
                          cell64 (a + 16#64) mdA ⋆ region (a + 24#64) (eA.cap - 24) ⋆
                          array64 mdA lsA ⋆
                          region (mdA + BitVec.ofNat 64 (lsA.length * 8))
                            (lcA - lsA.length * 8) ⋆
                          LeanObjHdr.bytesRep.atPtr b eB.hdr ⋆
                          cell (t := i32) (b + 8#64) maB ⋆ cell (t := i32) (b + 12#64) msB ⋆
                          cell64 (b + 16#64) mdB ⋆ region (b + 24#64) (eB.cap - 24) ⋆
                          array64 mdB lsB ⋆
                          region (mdB + BitVec.ofNat 64 (lsB.length * 8))
                            (lcB - lsB.length * 8) ⋆ R,
                          by framecalc using hmAB, ?_⟩
                        rintro lp m1 (⟨rfl, _, hm1⟩ |
                          ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit,
                            hlpNone, hm1⟩)
                        · sym =>
                            fsteps
                            ftactic =>
                              refine Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, ?_⟩
                              have h1 := closeAB (m' := m1)
                                (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                                (by framecalc using hm1)
                              exact sep_cast h1 (by ac_rfl)
                        · change (BitVec.ofNat 64 nNat <<< (3 : BitVec 64)).toNat ≤ lcap
                            at hlcapGe
                          rw [hshl3] at hlcapGe
                          have hlcapLe : lcap ≤ 2 ^ 64 := by omega
                          obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
                              (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                               lkRtMetaMem rt rm ⋆ LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆
                               cell (t := i32) (a + 8#64) maA ⋆ cell (t := i32) (a + 12#64) msA ⋆
                               region (a + 24#64) (eA.cap - 24) ⋆
                               region (mdA + BitVec.ofNat 64 (lsA.length * 8))
                                 (lcA - lsA.length * 8) ⋆
                               LeanObjHdr.bytesRep.atPtr b eB.hdr ⋆
                               cell (t := i32) (b + 8#64) maB ⋆ cell (t := i32) (b + 12#64) msB ⋆
                               region (b + 24#64) (eB.cap - 24) ⋆
                               region (mdB + BitVec.ofNat 64 (lsB.length * 8))
                                 (lcB - lsB.length * 8) ⋆ R) := ⟨_, rfl⟩
                          have hm1r : (region lp lcap ⋆
                              (cell64 (a + 16#64) mdA ⋆ cell64 (b + 16#64) mdB ⋆
                               array64 mdA lsA ⋆ array64 mdB lsB ⋆ Rest)) m1 := by
                            rw [hRestEq]; framecalc using hm1
                          clear hm1 hmAB hmA
                          obtain ⟨dstXs, hdstLen, hm1a⟩ :=
                            region_split_array64 (p := lp) (n := nNat) (cap := lcap)
                              (R := cell64 (a + 16#64) mdA ⋆ cell64 (b + 16#64) mdB ⋆
                                array64 mdA lsA ⋆ array64 mdB lsB ⋆ Rest)
                              hlcapGe hlcapLe hm1r
                          clear hm1r
                          sym =>
                            fsteps
                            ftactic =>
                              refine wp_call_spec hBitwise ?_
                              dsimp only [vals, Arg.val]
                              have hnaBvNat : (BitVec.ofNat 64 naNat).toNat = naNat := by
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnaLt64]
                              have hnbBvNat : (BitVec.ofNat 64 nbNat).toNat = nbNat := by
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnbLt64]
                              refine ⟨lsA, lsB, dstXs,
                                region (lp + BitVec.ofNat 64 (nNat * 8)) (lcap - nNat * 8) ⋆
                                cell64 (a + 16#64) mdA ⋆ cell64 (b + 16#64) mdB ⋆ Rest,
                                hop,
                                by rw [hnaBvNat]; exact Nat.le_refl _,
                                by rw [hnbBvNat]; exact Nat.le_refl _,
                                by rw [hnaBvNat, hnbBvNat, hdstLen]; exact Nat.le_refl _,
                                by framecalc using hm1a, ?_⟩
                              intro outXs' m3 houtLen' htnLe hvalOut hm3
                              have haTake : limbsVal (lsA.take
                                  (BitVec.ofNat 64 naNat).toNat) = aVal := by
                                rw [hnaBvNat, List.take_length]; exact hvalA
                              have hbTake : limbsVal (lsB.take
                                  (BitVec.ofNat 64 nbNat).toNat) = bVal := by
                                rw [hnbBvNat, List.take_length]; exact hvalB
                              have hresEq : (if op = 0#64 then
                                    (limbsVal (lsA.take (BitVec.ofNat 64 naNat).toNat)).land
                                      (limbsVal (lsB.take (BitVec.ofNat 64 nbNat).toNat))
                                  else if op = 1#64 then
                                    (limbsVal (lsA.take (BitVec.ofNat 64 naNat).toNat)).lor
                                      (limbsVal (lsB.take (BitVec.ofNat 64 nbNat).toNat))
                                  else
                                    (limbsVal (lsA.take (BitVec.ofNat 64 naNat).toNat)).xor
                                      (limbsVal (lsB.take (BitVec.ofNat 64 nbNat).toNat))) =
                                  lkBwNatRes op aVal bVal := by
                                rw [haTake, hbTake]; rfl
                              rw [hresEq] at htnLe hvalOut ⊢
                              let tn := limbLenNat (lkBwNatRes op aVal bVal)
                              have houtN : outXs'.length = nNat := houtLen'.trans hdstLen
                              have htnLeN : tn ≤ nNat := by rw [hdstLen] at htnLe; exact htnLe
                              have htnLt64 : tn < 2 ^ 64 := by omega
                              have hm3Shr := array64_shrink_prefix (p := lp) (xs := outXs')
                                (k := tn) (cap := lcap)
                                (R := array64 mdA lsA ⋆ array64 mdB lsB ⋆
                                  cell64 (a + 16#64) mdA ⋆ cell64 (b + 16#64) mdB ⋆ Rest) (m := m3)
                                (by omega) (by rw [houtN]; exact hlcapGe) hlcapLe
                                (by rw [houtN]; framecalc using hm3)
                              rw [hRestEq] at hm3Shr
                              have htkLen : (outXs'.take tn).length = tn :=
                                List.length_take_of_le (by omega)
                              have hm3Closed : (MultiHeapInv rt regs1
                                  (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                                  array64 lp (outXs'.take tn) ⋆
                                  region (lp + BitVec.ofNat 64 ((outXs'.take tn).length * 8))
                                    (lcap - (outXs'.take tn).length * 8) ⋆
                                  (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R)) m3 := by
                                have h1 := closeAB (m' := m3)
                                  (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                                    lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                                    region (lp + BitVec.ofNat 64 (tn * 8)) (lcap - tn * 8) ⋆ R)
                                  (by framecalc using hm3Shr)
                                rw [htkLen]; framecalc using h1
                              refine wp_call_spec hFinish ?_
                              dsimp only [vals, Arg.val]
                              refine ⟨regs, regs1, live, rm, outXs'.take tn, lcap,
                                lkBwNatRes op aVal bVal, LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R,
                                hgeom1, hlpNe, hlpMod, hlpNone,
                                by rw [htkLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64],
                                by rw [htkLen]; omega,
                                by rw [htkLen]; omega, hlcapLe, hvalOut, hm3Closed, ?_⟩
                              intro p m' hout; dsimp only [wp]; exact hQ p m' (Or.inr hout)
                  · sym =>
                      fsteps
                      all_goals
                        ftactic =>
                          dsimp only [nNat]
                          first
                          | exact ⟨bw_n_min_l (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                          | exact ⟨bw_n_min_r (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                          | exact ⟨bw_n_max_l (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                          | exact ⟨bw_n_max_r (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
            · sym =>
                fsteps
                ftactic => exact ⟨hnb64, rfl⟩
      · sym =>
          fsteps
          ftactic => exact ⟨hna64, rfl⟩

public section

theorem lk_nat_bitwise_slow_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hBitwise : Γ.Has "bn_bitwise" bnBitwiseSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatBitwiseSlowSpec xs m Q X → Func.wp Γ lk_nat_bitwise_slow.body xs m Q X := by
  rintro ⟨rt, op, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, R, hop, hm, hQ⟩
  by_cases ha : aVal ≤ lkMaxSmallNat
  · by_cases hb : bVal ≤ lkMaxSmallNat
    · exact lk_nat_bitwise_slow_scalar_wp Γ rt op a b m Q X regs live rm aVal bVal R hop ha hb hm hQ
    · exact lk_nat_bitwise_slow_sc_mpz_wp Γ hMalloc hBitwise hFinish rt op a b m Q X regs live rm
        aVal bVal R hop ha (Nat.lt_of_not_le hb) hm hQ
  · by_cases hb : bVal ≤ lkMaxSmallNat
    · exact lk_nat_bitwise_slow_mpz_sc_wp Γ hMalloc hBitwise hFinish rt op a b m Q X regs live rm
        aVal bVal R hop (Nat.lt_of_not_le ha) hb hm hQ
    · exact lk_nat_bitwise_slow_mpz_mpz_wp Γ hMalloc hBitwise hFinish rt op a b m Q X regs live rm
        aVal bVal R hop (Nat.lt_of_not_le ha) (Nat.lt_of_not_le hb) hm hQ

theorem lk_nat_land_wp (Γ : Env)
    (hSlow : Γ.Has "lk_nat_bitwise_slow" lkNatBitwiseSlowSpec) :
    ∀ xs m Q X, lkNatLandSpec xs m Q X → Func.wp Γ lk_nat_land.body xs m Q X := by
  rintro ⟨rt, _pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_land, lk_nat_land_body]
  by_cases hsc : aVal ≤ lkMaxSmallNat ∧ bVal ≤ lkMaxSmallNat
  · obtain ⟨ha, hb⟩ := hsc
    obtain ⟨_, haSc, haUnbox, _⟩ := lkNatMem_scalar_props (o := a) ha
      (sep_cast hm (by ac_rfl) : (LkNatMem a aVal ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem b bVal ⋆ R)) m)
    obtain ⟨_, hbSc, hbUnbox, _⟩ := lkNatMem_scalar_props (o := b) hb
      (sep_cast hm (by ac_rfl) : (LkNatMem b bVal ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem a aVal ⋆ R)) m)
    have hmask : ((a &&& b) &&& 1#64) = 1#64 := bv64_and_mask_both_scalar haSc hbSc
    have hle := nat_land_le_small ha hb
    sym =>
      fsteps
      ftactic =>
        refine Or.inr ?_
        unfold LkNatOut; simp only [hle, ↓reduceIte]
        have hbv : (a >>> (1 : BitVec 64)) &&& (b >>> (1 : BitVec 64)) =
            BitVec.ofNat 64 (Nat.land aVal bVal) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and, bv64_shr1_toNat haUnbox, bv64_shr1_toNat hbUnbox,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
          rfl
        refine ⟨by change (((a >>> (1 : BitVec 64)) &&& (b >>> (1 : BitVec 64))) <<<
            (1 : BitVec 64)) ||| 1#64 = _; rw [hbv]; exact lkBox_eq_shl1 _,
          regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
  · have hmask : ((a &&& b) &&& 1#64) = 0#64 := by
      by_cases ha : aVal ≤ lkMaxSmallNat
      · have hgtB : lkMaxSmallNat < bVal := by omega
        obtain ⟨_, _, _, _, _, _, hbSc, _⟩ := lkNatMem_mpz_props hgtB
          (sep_cast hm (by ac_rfl) : (LkNatMem b bVal ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem a aVal ⋆ R)) m)
        exact bv64_and_mask_right_mpz hbSc
      · have hgtA : lkMaxSmallNat < aVal := by omega
        obtain ⟨_, _, _, _, _, _, haSc, _⟩ := lkNatMem_mpz_props hgtA
          (sep_cast hm (by ac_rfl) : (LkNatMem a aVal ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem b bVal ⋆ R)) m)
        exact bv64_and_mask_left_mpz haSc
    sym =>
      fsteps
      ftactic =>
        refine wp_call_spec hSlow ?_
        dsimp only [vals, Arg.val]
        refine ⟨regs, live, rm, aVal, bVal, R, Or.inl rfl, hm, fun p m1 hout => ?_⟩
        dsimp only [wp]
        exact hQ p m1 (by simpa [lkBwNatRes] using hout)

theorem lk_nat_lor_wp (Γ : Env)
    (hSlow : Γ.Has "lk_nat_bitwise_slow" lkNatBitwiseSlowSpec) :
    ∀ xs m Q X, lkNatLorSpec xs m Q X → Func.wp Γ lk_nat_lor.body xs m Q X := by
  rintro ⟨rt, _pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_lor, lk_nat_lor_body]
  by_cases hsc : aVal ≤ lkMaxSmallNat ∧ bVal ≤ lkMaxSmallNat
  · obtain ⟨ha, hb⟩ := hsc
    obtain ⟨_, haSc, haUnbox, _⟩ := lkNatMem_scalar_props (o := a) ha
      (sep_cast hm (by ac_rfl) : (LkNatMem a aVal ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem b bVal ⋆ R)) m)
    obtain ⟨_, hbSc, hbUnbox, _⟩ := lkNatMem_scalar_props (o := b) hb
      (sep_cast hm (by ac_rfl) : (LkNatMem b bVal ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem a aVal ⋆ R)) m)
    have hmask : ((a &&& b) &&& 1#64) = 1#64 := bv64_and_mask_both_scalar haSc hbSc
    have hle := nat_lor_le_small ha hb
    sym =>
      fsteps
      ftactic =>
        unfold LkNatOut; simp only [hle, ↓reduceIte]
        have hbv : (a >>> (1 : BitVec 64)) ||| (b >>> (1 : BitVec 64)) =
            BitVec.ofNat 64 (Nat.lor aVal bVal) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_or, bv64_shr1_toNat haUnbox, bv64_shr1_toNat hbUnbox,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
          rfl
        refine ⟨by change (((a >>> (1 : BitVec 64)) ||| (b >>> (1 : BitVec 64))) <<<
            (1 : BitVec 64)) ||| 1#64 = _; rw [hbv]; exact lkBox_eq_shl1 _,
          regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
  · have ⟨hmask, hgtLor⟩ : ((a &&& b) &&& 1#64) = 0#64 ∧ lkMaxSmallNat < Nat.lor aVal bVal := by
      by_cases ha : aVal ≤ lkMaxSmallNat
      · have hgtB : lkMaxSmallNat < bVal := by omega
        obtain ⟨_, _, _, _, _, _, hbSc, _⟩ := lkNatMem_mpz_props hgtB
          (sep_cast hm (by ac_rfl) : (LkNatMem b bVal ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem a aVal ⋆ R)) m)
        exact ⟨bv64_and_mask_right_mpz hbSc, lkMaxSmallNat_lt_lor_right hgtB⟩
      · have hgtA : lkMaxSmallNat < aVal := by omega
        obtain ⟨_, _, _, _, _, _, haSc, _⟩ := lkNatMem_mpz_props hgtA
          (sep_cast hm (by ac_rfl) : (LkNatMem a aVal ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem b bVal ⋆ R)) m)
        exact ⟨bv64_and_mask_left_mpz haSc, lkMaxSmallNat_lt_lor_left hgtA⟩
    sym =>
      fsteps
      ftactic =>
        refine wp_call_spec hSlow ?_
        dsimp only [vals, Arg.val]
        refine ⟨regs, live, rm, aVal, bVal, R, Or.inr (Or.inl rfl), hm, fun p m1 hout => ?_⟩
        dsimp only [wp]
        have hout1 : LkNatOutMaybeOom rt regs live rm (Nat.lor aVal bVal) p
            (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m1 := by
          simpa [lkBwNatRes] using hout
        exact hQ p m1 (lkNatOutMaybeOom_to_lkNatOut hgtLor hout1)

theorem lk_nat_lxor_wp (Γ : Env)
    (hSlow : Γ.Has "lk_nat_bitwise_slow" lkNatBitwiseSlowSpec) :
    ∀ xs m Q X, lkNatLxorSpec xs m Q X → Func.wp Γ lk_nat_lxor.body xs m Q X := by
  rintro ⟨rt, _pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_lxor, lk_nat_lxor_body]
  by_cases hsc : aVal ≤ lkMaxSmallNat ∧ bVal ≤ lkMaxSmallNat
  · obtain ⟨ha, hb⟩ := hsc
    obtain ⟨_, haSc, haUnbox, _⟩ := lkNatMem_scalar_props (o := a) ha
      (sep_cast hm (by ac_rfl) : (LkNatMem a aVal ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem b bVal ⋆ R)) m)
    obtain ⟨_, hbSc, hbUnbox, _⟩ := lkNatMem_scalar_props (o := b) hb
      (sep_cast hm (by ac_rfl) : (LkNatMem b bVal ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem a aVal ⋆ R)) m)
    have hmask : ((a &&& b) &&& 1#64) = 1#64 := bv64_and_mask_both_scalar haSc hbSc
    have hle := nat_xor_le_small ha hb
    sym =>
      fsteps
      ftactic =>
        refine Or.inr ?_
        unfold LkNatOut; simp only [hle, ↓reduceIte]
        have hbv : (a >>> (1 : BitVec 64)) ^^^ (b >>> (1 : BitVec 64)) =
            BitVec.ofNat 64 (Nat.xor aVal bVal) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_xor, bv64_shr1_toNat haUnbox, bv64_shr1_toNat hbUnbox,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
          rfl
        refine ⟨by change (((a >>> (1 : BitVec 64)) ^^^ (b >>> (1 : BitVec 64))) <<<
            (1 : BitVec 64)) ||| 1#64 = _; rw [hbv]; exact lkBox_eq_shl1 _,
          regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
  · have hmask : ((a &&& b) &&& 1#64) = 0#64 := by
      by_cases ha : aVal ≤ lkMaxSmallNat
      · have hgtB : lkMaxSmallNat < bVal := by omega
        obtain ⟨_, _, _, _, _, _, hbSc, _⟩ := lkNatMem_mpz_props hgtB
          (sep_cast hm (by ac_rfl) : (LkNatMem b bVal ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem a aVal ⋆ R)) m)
        exact bv64_and_mask_right_mpz hbSc
      · have hgtA : lkMaxSmallNat < aVal := by omega
        obtain ⟨_, _, _, _, _, _, haSc, _⟩ := lkNatMem_mpz_props hgtA
          (sep_cast hm (by ac_rfl) : (LkNatMem a aVal ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem b bVal ⋆ R)) m)
        exact bv64_and_mask_left_mpz haSc
    sym =>
      fsteps
      ftactic =>
        refine wp_call_spec hSlow ?_
        dsimp only [vals, Arg.val]
        refine ⟨regs, live, rm, aVal, bVal, R, Or.inr (Or.inr rfl), hm, fun p m1 hout => ?_⟩
        dsimp only [wp]
        exact hQ p m1 (by simpa [lkBwNatRes] using hout)

end

/-! ## 4. Shift Helpers & Proofs (`lk_nat_shl`, `lk_nat_shr`) -/

private theorem bv64_div64_toNat (sh : BitVec 64) :
    (sh >>> OfNat.ofNat 6).toNat = sh.toNat / 64 := by
  change (sh >>> (6 : BitVec 64)).toNat = sh.toNat / 64
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    show ((6 : BitVec 64)).toNat = 6 from rfl, Nat.shiftRight_eq_div_pow]

private theorem bv64_mod64_toNat (sh : BitVec 64) :
    (sh &&& 63#64).toNat = sh.toNat % 64 := by
  rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem list_append_set_right {α : Type} : ∀ (l1 l2 : List α) (i : Nat) (v : α),
    (l1 ++ l2).set (l1.length + i) v = l1 ++ l2.set i v
  | [], _, _, _ => by simp
  | _ :: l1, l2, i, v => by simp [Nat.succ_add, list_append_set_right l1 l2 i v]

private theorem list_replicate_set_two {xs : List (BitVec 64)} {w : Nat} (lo hi : BitVec 64)
    (hlen : xs.length = w + 2) :
    ((List.replicate w 0#64 ++ xs.drop w).set w lo).set (w + 1) hi =
      List.replicate w 0#64 ++ [lo, hi] := by
  have hdropLen : (xs.drop w).length = 2 := by simp [hlen]
  cases hdrop : xs.drop w with
  | nil => simp [hdrop] at hdropLen
  | cons x0 tl =>
    cases tl with
    | nil => simp [hdrop] at hdropLen
    | cons x1 tl2 =>
      cases tl2 with
      | nil =>
        have h1 := list_append_set_right (List.replicate w 0#64) [x0, x1] 0 lo
        simp only [List.length_replicate, Nat.add_zero] at h1
        have h2 := list_append_set_right (List.replicate w 0#64) [lo, x1] 1 hi
        simp only [List.length_replicate] at h2
        rw [h1]; exact h2
      | cons _ _ => simp [hdrop] at hdropLen

private theorem shl_gt_small_of_ge63 {aVal bVal : Nat} (ha : 0 < aVal) (hb : 63 ≤ bVal) :
    lkMaxSmallNat < aVal <<< bVal := by
  unfold lkMaxSmallNat
  rw [Nat.shiftLeft_eq]
  have h1 : 2 ^ 63 ≤ 2 ^ bVal := Nat.pow_le_pow_right Nat.two_pos hb
  have h2 : 2 ^ bVal ≤ aVal * 2 ^ bVal := Nat.le_mul_of_pos_left _ ha
  omega

private theorem shl_gt_small_of_a_gt {aVal bVal : Nat} (ha : lkMaxSmallNat < aVal) :
    lkMaxSmallNat < aVal <<< bVal := by
  rw [Nat.shiftLeft_eq]
  have h2 : aVal ≤ aVal * 2 ^ bVal := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bVal)
  omega

private theorem lkNatPairMem_a_zero {a b : BitVec 64} {bVal : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkNatPairMem a b 0 bVal ⋆ R) m) : a = 1#64 := by
  have h0 : 0 ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; decide
  rcases sep_or_l.mp hm with hAl | hDj
  · rw [sep_pure_l, sep_pure_l] at hAl
    exact (lkNatMem_scalar_props h0 hAl.2.2).1.trans lkBox_zero_eq_one
  · exact (lkNatMem_scalar_props h0 (sep_cast hDj (by ac_rfl) :
      (LkNatMem a 0 ⋆ (LkNatMem b bVal ⋆ R)) m)).1.trans lkBox_zero_eq_one

private theorem lkNatPairMem_a_pos_ne_one {a b : BitVec 64} {aVal bVal : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hpos : 0 < aVal) (hm : (LkNatPairMem a b aVal bVal ⋆ R) m) : a ≠ 1#64 := by
  have aux : ∀ {G : Mem 64 → Prop}, (LkNatMem a aVal ⋆ G) m → a ≠ 1#64 := by
    intro G hG
    by_cases ha : aVal ≤ lkMaxSmallNat
    · obtain ⟨rfl, _⟩ := lkNatMem_scalar_props ha hG
      exact lkBox_ne_one_of_pos hpos ha
    · obtain ⟨_, _, _, _, _, _, haSc, _⟩ := lkNatMem_mpz_props (Nat.lt_of_not_le ha) hG
      exact mpz_ne_one_of_not_scalar haSc
  rcases sep_or_l.mp hm with hAl | hDj
  · rw [sep_pure_l, sep_pure_l] at hAl; exact aux hAl.2.2
  · exact aux (sep_cast hDj (by ac_rfl) : (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ R)) m)

private theorem lkNatPairMem_b_mpz_props {a b : BitVec 64} {aVal bVal : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hgtB : lkMaxSmallNat < bVal) (hm : (LkNatPairMem a b aVal bVal ⋆ R) m) :
    isTaggedScalar b = false ∧ aVal < 2 ^ bVal := by
  have hb63 : 2 ^ 63 ≤ bVal := by unfold lkMaxSmallNat at hgtB; omega
  have hltPow : ∀ {G : Mem 64 → Prop}, (LkNatMem a aVal ⋆ G) m → aVal < 2 ^ bVal := by
    intro G hG
    by_cases ha : aVal ≤ lkMaxSmallNat
    · have h1 : aVal < 2 ^ 63 := by unfold lkMaxSmallNat at ha; omega
      exact Nat.lt_trans (Nat.lt_of_lt_of_le h1 hb63) Nat.lt_two_pow_self
    · obtain ⟨_, _, _, _, lsA, _, _, _, _, _, _, hlenMaxA, _, _, hvalA, _⟩ :=
        lkNatMem_mpz_props (Nat.lt_of_not_le ha) hG
      have h1 : aVal < 2 ^ (64 * lsA.length) := hvalA ▸ limbsVal_lt_pow lsA
      have h2 : 64 * lsA.length ≤ bVal := by unfold lkMaxMpzLimbs at hlenMaxA; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right Nat.two_pos h2)
  rcases sep_or_l.mp hm with hAl | hDj
  · rw [sep_pure_l, sep_pure_l] at hAl
    obtain ⟨rfl, rfl, hmA⟩ := hAl
    obtain ⟨_, _, _, _, _, _, hbSc, _⟩ := lkNatMem_mpz_props hgtB hmA
    exact ⟨hbSc, hltPow hmA⟩
  · obtain ⟨_, _, _, _, _, _, hbSc, _⟩ := lkNatMem_mpz_props hgtB (sep_cast hDj (by ac_rfl) :
      (LkNatMem b bVal ⋆ (LkNatMem a aVal ⋆ R)) m)
    exact ⟨hbSc, hltPow (sep_cast hDj (by ac_rfl) : (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ R)) m)⟩

private theorem lkNatPairMem_both_scalar {a b : BitVec 64} {aVal bVal : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (ha : aVal ≤ lkMaxSmallNat) (hb : bVal ≤ lkMaxSmallNat)
    (hm : (LkNatPairMem a b aVal bVal ⋆ R) m) :
    isTaggedScalar a = true ∧ (lkUnbox a).toNat = aVal ∧
    isTaggedScalar b = true ∧ (lkUnbox b).toNat = bVal := by
  rcases sep_or_l.mp hm with hAl | hDj
  · rw [sep_pure_l, sep_pure_l] at hAl
    obtain ⟨rfl, rfl, hmA⟩ := hAl
    obtain ⟨_, h1, h2, _⟩ := lkNatMem_scalar_props ha hmA
    exact ⟨h1, h2, h1, h2⟩
  · obtain ⟨_, h1, h2, _⟩ := lkNatMem_scalar_props ha (sep_cast hDj (by ac_rfl) :
      (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ R)) m)
    obtain ⟨_, h3, h4, _⟩ := lkNatMem_scalar_props hb (sep_cast hDj (by ac_rfl) :
      (LkNatMem b bVal ⋆ (LkNatMem a aVal ⋆ R)) m)
    exact ⟨h1, h2, h3, h4⟩

private theorem lkNatPairMem_mpz_scalar_disj {a b : BitVec 64} {aVal bVal : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hgtA : lkMaxSmallNat < aVal) (hb : bVal ≤ lkMaxSmallNat)
    (hm : (LkNatPairMem a b aVal bVal ⋆ R) m) :
    (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m := by
  rcases sep_or_l.mp hm with hAl | hDj
  · rw [sep_pure_l, sep_pure_l] at hAl; omega
  · exact sep_cast hDj (by ac_rfl)

private theorem lkNatPairMem_b_scalar_props {a b : BitVec 64} {aVal bVal : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hb : bVal ≤ lkMaxSmallNat) (hm : (LkNatPairMem a b aVal bVal ⋆ R) m) :
    isTaggedScalar b = true ∧ (lkUnbox b).toNat = bVal := by
  by_cases ha : aVal ≤ lkMaxSmallNat
  · exact (lkNatPairMem_both_scalar ha hb hm).2.2
  · have hD := lkNatPairMem_mpz_scalar_disj (Nat.lt_of_not_le ha) hb hm
    obtain ⟨_, h1, h2, _⟩ := lkNatMem_scalar_props hb (sep_cast hD (by ac_rfl) :
      (LkNatMem b bVal ⋆ (LkNatMem a aVal ⋆ R)) m)
    exact ⟨h1, h2⟩

private theorem sep_pair_front {rt a b : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {rm : LkRtMeta} {aVal bVal : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m) :
    (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem lk_nat_shl_sc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hZero : Γ.Has "bn_zero" bnZeroSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt pool a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (aVal bVal : Nat) (R : Mem 64 → Prop)
    (haPos : 0 < aVal) (haLe : aVal ≤ lkMaxSmallNat) (hbU32 : bVal ≤ 0xFFFFFFFF)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m)
    (hQ : ∀ p m', LkNatOut rt regs live rm (aVal <<< bVal) p
      (LkNatPairMem a b aVal bVal ⋆ R) m' → Q (p, ()) m') :
    Func.wp Γ lk_nat_shl.body (rt, pool, a, b, ()) m Q X := by
  have hbLe : bVal ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; omega
  have haNe1 : a ≠ 1#64 := lkNatPairMem_a_pos_ne_one haPos (sep_pair_front hm)
  obtain ⟨haSc, haUnbox, hbSc, hbUnbox⟩ :=
    lkNatPairMem_both_scalar haLe hbLe (sep_pair_front hm)
  have hsa : (a &&& 1#64) = 1#64 := and_one_eq_one_of_scalar haSc
  have hsb : (b &&& 1#64) = 1#64 := and_one_eq_one_of_scalar hbSc
  have huaToNat : (a >>> OfNat.ofNat 1).toNat = aVal := bv64_shr1_toNat haUnbox
  have hshToNat : (b >>> OfNat.ofNat 1).toNat = bVal := bv64_shr1_toNat hbUnbox
  have hshNotGt : ¬ (0xFFFFFFFF : Nat) < (b >>> OfNat.ofNat 1).toNat := by omega
  let sh : BitVec 64 := b >>> OfNat.ofNat 1
  let ua : BitVec 64 := a >>> OfNat.ofNat 1
  let ws : BitVec 64 := sh >>> OfNat.ofNat 6
  let bs : BitVec 64 := sh &&& 63#64
  have hshEq : sh.toNat = bVal := hshToNat
  have huaEq : ua.toNat = aVal := huaToNat
  have hwsToNat : ws.toNat = bVal / 64 := by rw [bv64_div64_toNat, hshToNat]
  have hbsToNat : bs.toNat = bVal % 64 := by rw [bv64_mod64_toNat, hshToNat]
  have hbsLt64 : bs.toNat < 64 := by omega
  have hdivMod : 64 * ws.toNat + bs.toNat = bVal := by omega
  dsimp only [Func.wp, lk_nat_shl, lk_nat_shl_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun _ mJ => mJ = m ∧ lkMaxSmallNat < aVal <<< bVal)
        (fun _ _ mJ ⟨hmJ, hgtSmall⟩ => ?_) (fun J hJ => ?_)
      · subst mJ
        have hwsNotGt : ¬ (0x0FFFFFFD : Nat) < ws.toNat := by omega
        have hcapToNat : (ws + 2#64).toNat = ws.toNat + 2 := by
          rw [BitVec.toNat_add, hwsToNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hshl3 : ((ws + 2#64) <<< (3 : BitVec 64)).toNat = (ws.toNat + 2) * 8 := by
          rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hcapToNat,
            show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
            show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
        sym =>
          fsteps
          ftactic =>
            refine wp_call_spec hMalloc ?_
            dsimp only [vals, Arg.val]
            refine ⟨regs, live, lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R,
              by framecalc using hm, ?_⟩
            rintro lp0 m1 (⟨rfl, _, hm1⟩ |
              ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
            · sym =>
                fsteps
                ftactic =>
                  unfold LkNatOut; simp only [show ¬ aVal <<< bVal ≤ lkMaxSmallNat by omega,
                    ↓reduceIte]
                  exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast hm1 (by ac_rfl)⟩
            · change ((ws + 2#64) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
              rw [hshl3] at hlcapGe
              have hlcapLe : lcap ≤ 2 ^ 64 := by omega
              obtain ⟨dstXs, hdstLen, hm1a⟩ :=
                region_split_array64 (p := lp0) (n := ws.toNat + 2) (cap := lcap)
                  (R := MultiHeapInv rt regs1 (AllocMap.insert live lp0 lcap) ⋆
                    lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) (m := m1)
                  hlcapGe hlcapLe (by framecalc using hm1)
              clear hm1
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_call_spec hZero ?_
                  dsimp only [vals, Arg.val]
                  refine ⟨dstXs,
                    region (lp0 + BitVec.ofNat 64 ((ws.toNat + 2) * 8))
                      (lcap - (ws.toNat + 2) * 8) ⋆
                    MultiHeapInv rt regs1 (AllocMap.insert live lp0 lcap) ⋆
                    lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R,
                    by change ws.toNat ≤ dstXs.length; omega, by framecalc using hm1a, ?_⟩
                  intro m2 hm2
                  let dstXs1 := List.replicate ws.toNat 0#64 ++ dstXs.drop ws.toNat
                  have hdst1Len : dstXs1.length = ws.toNat + 2 := by
                    dsimp [dstXs1]; simp [hdstLen]
                  have hwsIdx : (ws * 8#64).toNat / 8 = ws.toNat := by
                    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                      Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                  have hwsLt1 : (ws * 8#64).toNat / 8 < dstXs1.length := by omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i m3 pk3 hpk3 hpk3Len hm3
                      let hiRef : BitVec 64 :=
                        if bs.toNat = 0 then 0#64 else ua >>> (64 - bs.toNat)
                      refine wp_join_group
                        (fun (p : Tup Val [i64]) mJ => p.1 = hiRef ∧ mJ = m3)
                        (fun _ ⟨hiBv, ⟨⟩⟩ mJ ⟨hhiEq, hmJ⟩ => ?_) (fun J2 hJ2 => ?_)
                      · dsimp only at hhiEq; subst hhiEq; subst mJ
                        have hws1ToNat : (ws + 1#64).toNat = ws.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        have hws1Idx : ((ws + 1#64) * 8#64).toNat / 8 = ws.toNat + 1 := by
                          rw [BitVec.toNat_mul, hws1ToNat,
                            show (8#64 : BitVec 64).toNat = 8 from rfl,
                            Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                        have hws1Lt : ((ws + 1#64) * 8#64).toNat / 8 < pk3.length := by
                          rw [hpk3Len, hdst1Len]; omega
                        sym =>
                          fsteps
                          ftactic =>
                            rename_i m4 pk4 hpk4 hpk4Len hm4
                            have hpk4Eq : pk4 = List.replicate ws.toNat 0#64 ++
                                [ua <<< bs.toNat, hiRef] := by
                              have hbsMod : bs.toNat % 64 = bs.toNat := Nat.mod_eq_of_lt hbsLt64
                              have hbDiv : b.toNat / 2 / 64 = ws.toNat := by
                                rw [hwsToNat, ← hshEq]
                                change b.toNat / 2 / 64 = (b >>> (1 : BitVec 64)).toNat / 64
                                rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
                                  show ((1 : BitVec 64)).toNat = 1 from rfl,
                                  Nat.shiftRight_eq_div_pow, Nat.pow_one]
                              rw [hpk4, hpk3, hbDiv]
                              change ((List.replicate ws.toNat 0#64 ++ dstXs.drop ws.toNat).set
                                ws.toNat (ua <<< (bs.toNat % 64))).set (ws.toNat + 1) hiRef = _
                              rw [hbsMod]
                              exact list_replicate_set_two (ua <<< bs.toNat) hiRef hdstLen
                            have hpk4Val : limbsVal pk4 = aVal <<< bVal := by
                              rw [hpk4Eq, ← huaToNat, ← hdivMod]
                              exact limbsVal_shl_u64 ua ws.toNat bs.toNat hbsLt64
                            have hlen4 : pk4.length = ws.toNat + 2 := hpk4Len.trans
                              (hpk3Len.trans hdst1Len)
                            refine wp_call_spec hFinish ?_
                            dsimp only [vals, Arg.val]
                            refine ⟨regs, regs1, live, rm, pk4, lcap, aVal <<< bVal,
                              LkNatPairMem a b aVal bVal ⋆ R,
                              hgeom1, hlpNe, hlpMod, hlpNone,
                              by rw [hlen4]; exact hcapToNat,
                              by rw [hlen4]; unfold lkMaxMpzLimbs; omega,
                              by rw [hlen4]; exact hlcapGe, hlcapLe, hpk4Val,
                              by rw [hlen4]; framecalc using hm4, ?_⟩
                            intro p m' hout; dsimp only [wp]; exact hQ p m' hout
                      · sym =>
                          fsteps
                          · ftactic =>
                              have hbs0 : bs.toNat = 0 := by
                                have h0 : bs = 0#64 := by assumption
                                rw [h0]; rfl
                              exact ⟨by simp [hiRef, hbs0], rfl⟩
                          · ftactic =>
                              have hbsNe : bs.toNat ≠ 0 := fun hz => by
                                have hne : bs ≠ 0#64 := by assumption
                                exact hne (BitVec.eq_of_toNat_eq hz)
                              have hsub64 : (64#64 - bs).toNat % 64 = 64 - bs.toNat := by
                                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                                      (by change bs.toNat ≤ 64; omega)),
                                  show (64#64 : BitVec 64).toNat = 64 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              refine ⟨?_, rfl⟩
                              dsimp only [hiRef]; simp only [hbsNe, ↓reduceIte]
                              change ua >>> ((64#64 - bs).toNat % 64) = ua >>> (64 - bs.toNat)
                              rw [hsub64]
      · sym =>
          fsteps
          · ftactic =>
              have hlt63 : bVal < 63 := by
                have h1 : sh.toNat < 63 := by dsimp [sh]; c0_grind
                omega
              have hdivEq : (0x7FFFFFFFFFFFFFFF#64 >>> (sh.toNat % 64)).toNat =
                  lkMaxSmallNat / 2 ^ bVal := by
                rw [Nat.mod_eq_of_lt (by omega : sh.toNat < 64), BitVec.toNat_ushiftRight,
                  hshToNat, Nat.shiftRight_eq_div_pow]; rfl
              have huaLeDiv : aVal ≤ lkMaxSmallNat / 2 ^ bVal := by
                have h1 : ua.toNat ≤ (0x7FFFFFFFFFFFFFFF#64 >>> (sh.toNat % 64)).toNat := by
                  dsimp [ua, sh]; c0_grind
                rw [huaToNat, hdivEq] at h1; exact h1
              have hshlLe : aVal <<< bVal ≤ lkMaxSmallNat := by
                rw [Nat.shiftLeft_eq]
                exact Nat.le_trans (Nat.mul_le_mul_right _ huaLeDiv) (Nat.div_mul_le_self _ _)
              have hbvEq : ua <<< (sh.toNat % 64) = BitVec.ofNat 64 (aVal <<< bVal) := by
                apply BitVec.eq_of_toNat_eq
                rw [Nat.mod_eq_of_lt (by omega : sh.toNat < 64), BitVec.toNat_shiftLeft,
                  huaToNat, hshToNat, BitVec.toNat_ofNat]
              unfold LkNatOut; simp only [hshlLe, ↓reduceIte]
              refine ⟨by change ((ua <<< (sh.toNat % 64)) <<< (1 : BitVec 64)) ||| 1#64 = _
                         rw [hbvEq]; exact lkBox_eq_shl1 _,
                regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
          · ftactic =>
              have hlt63 : bVal < 63 := by
                have h1 : sh.toNat < 63 := by dsimp [sh]; c0_grind
                omega
              have hdivEq : (0x7FFFFFFFFFFFFFFF#64 >>> (sh.toNat % 64)).toNat =
                  lkMaxSmallNat / 2 ^ bVal := by
                rw [Nat.mod_eq_of_lt (by omega : sh.toNat < 64), BitVec.toNat_ushiftRight,
                  hshToNat, Nat.shiftRight_eq_div_pow]; rfl
              have huaGtDiv : lkMaxSmallNat / 2 ^ bVal < aVal := by
                have h1 : (0x7FFFFFFFFFFFFFFF#64 >>> (sh.toNat % 64)).toNat < ua.toNat := by
                  dsimp [ua, sh]; c0_grind
                rw [huaToNat, hdivEq] at h1; exact h1
              have hgtSmall : lkMaxSmallNat < aVal <<< bVal := by
                rw [Nat.shiftLeft_eq]
                have hdm := Nat.div_add_mod lkMaxSmallNat (2 ^ bVal)
                have hml := Nat.mod_lt lkMaxSmallNat (Nat.two_pow_pos bVal)
                have hmul : (lkMaxSmallNat / 2 ^ bVal + 1) * 2 ^ bVal ≤ aVal * 2 ^ bVal :=
                  Nat.mul_le_mul_right _ huaGtDiv
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (lkMaxSmallNat / 2 ^ bVal)] at hmul
                omega
              exact ⟨rfl, hgtSmall⟩
          · ftactic =>
              have hge63 : 63 ≤ bVal := by
                have h1 : 63 ≤ sh.toNat := by dsimp [sh]; c0_grind
                omega
              exact ⟨rfl, shl_gt_small_of_ge63 haPos hge63⟩

private theorem lk_nat_shl_mpz_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hShl : Γ.Has "bn_shl" bnShlSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt pool a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (aVal bVal : Nat) (R : Mem 64 → Prop)
    (hgtA : lkMaxSmallNat < aVal) (hbU32 : bVal ≤ 0xFFFFFFFF)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m)
    (hQ : ∀ p m', LkNatOut rt regs live rm (aVal <<< bVal) p
      (LkNatPairMem a b aVal bVal ⋆ R) m' → Q (p, ()) m') :
    Func.wp Γ lk_nat_shl.body (rt, pool, a, b, ()) m Q X := by
  have hbLe : bVal ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; omega
  have hgtRes : lkMaxSmallNat < aVal <<< bVal := shl_gt_small_of_a_gt hgtA
  have hDisj := lkNatPairMem_mpz_scalar_disj hgtA hbLe (sep_cast hm (by ac_rfl) :
    (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
  obtain ⟨hbEq, hbSc, hbUnbox, hmNoB⟩ := lkNatMem_scalar_props (o := b) hbLe
    (sep_cast hDisj (by ac_rfl) : (LkNatMem b bVal ⋆
      (LkNatMem a aVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
  obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hszA, hlenMaxA, hposA, htopA,
    hvalA, hmA⟩ := lkNatMem_mpz_props hgtA (sep_cast hmNoB (by ac_rfl) :
      (LkNatMem a aVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
  have haNe1 : a ≠ 1#64 := mpz_ne_one_of_not_scalar haSc
  have hsa : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
  have hsb : (b &&& 1#64) = 1#64 := and_one_eq_one_of_scalar hbSc
  have hshToNat : (b >>> OfNat.ofNat 1).toNat = bVal := bv64_shr1_toNat hbUnbox
  have hshNotGt : ¬ (0xFFFFFFFF : Nat) < (b >>> OfNat.ofNat 1).toNat := by omega
  let sh : BitVec 64 := b >>> OfNat.ofNat 1
  let ws : BitVec 64 := sh >>> OfNat.ofNat 6
  let bs : BitVec 64 := sh &&& 63#64
  have hwsToNat : ws.toNat = bVal / 64 := by rw [bv64_div64_toNat, hshToNat]
  have hbsToNat : bs.toNat = bVal % 64 := by rw [bv64_mod64_toNat, hshToNat]
  have hbsLt64 : bs.toNat < 64 := by omega
  have hdivMod : 64 * ws.toNat + bs.toNat = bVal := by omega
  have hna64 : (msA.setWidth 64).toNat = lsA.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
  have hnaNe0 : msA.setWidth 64 ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hna64] at this; change lsA.length = 0 at this; omega
  have hwsNotGt : ¬ (0x0FFFFFFF : Nat) < ws.toNat := by omega
  have hnaNotGt : ¬ (0x0FFFFFFF : Nat) < (msA.setWidth 64).toNat := by
    rw [hna64]; unfold lkMaxMpzLimbs at hlenMaxA; omega
  have hcapToNat : (ws + msA.setWidth 64 + 1#64).toNat = ws.toNat + lsA.length + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hna64, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega),
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have closePair : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
      (LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
       cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
       region (a + 24#64) (eA.cap - 24) ⋆ array64 mdA lsA ⋆
       region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆ G) m' →
      (LkNatPairMem a b aVal bVal ⋆ G) m' := by
    intro G m' hm'
    have h1 := lkNatMem_of_mpz hgtA haSc hpayA hwfA hmdA hszA hlenMaxA hposA htopA hvalA (R := G)
      (m := m') (by unfold LkHeapObj.atPtr; rw [hpayA]; unfold LkObjPayload.atPtr
                    simp only [hmdA, ↓reduceIte]; framecalc using hm')
    have h2 := lkNatMem_of_scalar hbLe hbEq (R := LkNatMem a aVal ⋆ G) h1
    exact sep_mono (fun _ h => Or.inr h) (sep_cast h2 (by ac_rfl))
  unfold LkHeapObj.atPtr at hmA; rw [hpayA] at hmA
  unfold LkObjPayload.atPtr at hmA; simp only [hmdA, ↓reduceIte] at hmA
  dsimp only [Func.wp, lk_nat_shl, lk_nat_shl_body]
  sym =>
    fsteps
    · ftactic =>
        unfold LkNatOut; simp only [show ¬ aVal <<< bVal ≤ lkMaxSmallNat by omega, ↓reduceIte]
        exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
    · ftactic =>
        have hcapMax : ws.toNat + lsA.length + 1 ≤ lkMaxMpzLimbs := by
          have h1 : (ws + msA.setWidth 64 + 1#64).toNat ≤ 0x0FFFFFFF := by
            dsimp [ws, sh]; c0_grind
          rw [hcapToNat] at h1; exact h1
        have hshl3 : ((ws + msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat =
            (ws.toNat + lsA.length + 1) * 8 := by
          rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hcapToNat,
            show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
            show (2 : Nat) ^ 3 = 8 from rfl,
            Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hcapMax; omega)]
        refine wp_call_spec hMalloc ?_
        dsimp only [vals, Arg.val]
        refine ⟨regs, live,
          lkRtMetaMem rt rm ⋆ LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆
          cell (t := i32) (a + 8#64) maA ⋆ cell (t := i32) (a + 12#64) msA ⋆
          cell64 (a + 16#64) mdA ⋆ region (a + 24#64) (eA.cap - 24) ⋆
          array64 mdA lsA ⋆
          region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆ R,
          by framecalc using hmA, ?_⟩
        rintro lp m1 (⟨rfl, _, hm1⟩ |
          ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
        · sym =>
            fsteps
            ftactic =>
              unfold LkNatOut; simp only [show ¬ aVal <<< bVal ≤ lkMaxSmallNat by omega, ↓reduceIte]
              have h1 := closePair (m' := m1)
                (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) (by framecalc using hm1)
              exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast h1 (by ac_rfl)⟩
        · change ((ws + msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
          rw [hshl3] at hlcapGe
          have hlcapLe : lcap ≤ 2 ^ 64 := by omega
          obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
              (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
               LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
               cell (t := i32) (a + 12#64) msA ⋆ region (a + 24#64) (eA.cap - 24) ⋆
               region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆ R) :=
            ⟨_, rfl⟩
          have hm1r : (region lp lcap ⋆ (cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest)) m1 := by
            rw [hRestEq]; framecalc using hm1
          clear hm1 hmA
          obtain ⟨dstXs, hdstLen, hm1a⟩ :=
            region_split_array64 (p := lp) (n := ws.toNat + lsA.length + 1) (cap := lcap)
              (R := cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest) hlcapGe hlcapLe hm1r
          clear hm1r
          sym =>
            fsteps
            ftactic =>
              refine wp_call_spec hShl ?_
              dsimp only [vals, Arg.val]
              refine ⟨lsA, dstXs,
                region (lp + BitVec.ofNat 64 ((ws.toNat + lsA.length + 1) * 8))
                  (lcap - (ws.toNat + lsA.length + 1) * 8) ⋆
                cell64 (a + 16#64) mdA ⋆ Rest,
                by rw [hna64]; exact Nat.le_refl _, hbsLt64,
                Or.inr (by rw [hna64, hdstLen]; exact Nat.le_refl _),
                by change ws.toNat + (msA.setWidth 64).toNat + 1 < 2 ^ 64
                   rw [hna64]; unfold lkMaxMpzLimbs at hcapMax; omega,
                by framecalc using hm1a, ?_⟩
              intro outXs' m2 houtLen' htnLe hvalOut hm2
              have hresEq : limbsVal (lsA.take (msA.setWidth 64).toNat) <<<
                  (64 * (b >>> OfNat.ofNat 1 >>> OfNat.ofNat 6).toNat +
                    (b >>> OfNat.ofNat 1 &&& 63).toNat) = aVal <<< bVal := by
                change limbsVal (lsA.take (msA.setWidth 64).toNat) <<<
                  (64 * ws.toNat + bs.toNat) = aVal <<< bVal
                rw [hna64, List.take_length, hvalA, hdivMod]
              rw [hresEq] at htnLe hvalOut ⊢
              let tn := limbLenNat (aVal <<< bVal)
              have houtN : outXs'.length = ws.toNat + lsA.length + 1 := houtLen'.trans hdstLen
              have htnLeCap : tn ≤ ws.toNat + lsA.length + 1 := by
                rw [hdstLen] at htnLe; exact htnLe
              have htnLt64 : tn < 2 ^ 64 := by unfold lkMaxMpzLimbs at hcapMax; omega
              have hm2Shr := array64_shrink_prefix (p := lp) (xs := outXs') (k := tn) (cap := lcap)
                (R := array64 mdA lsA ⋆ cell64 (a + 16#64) mdA ⋆ Rest) (m := m2)
                (by omega) (by rw [houtN]; exact hlcapGe) hlcapLe
                (by rw [houtN]; framecalc using hm2)
              rw [hRestEq] at hm2Shr
              have htkLen : (outXs'.take tn).length = tn := List.length_take_of_le (by omega)
              have hm2Closed : (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                  lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                  region (lp + BitVec.ofNat 64 ((outXs'.take tn).length * 8))
                    (lcap - (outXs'.take tn).length * 8) ⋆
                  (LkNatPairMem a b aVal bVal ⋆ R)) m2 := by
                have h1 := closePair (m' := m2)
                  (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                    lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                    region (lp + BitVec.ofNat 64 (tn * 8)) (lcap - tn * 8) ⋆ R)
                  (by framecalc using hm2Shr)
                rw [htkLen]; framecalc using h1
              refine wp_call_spec hFinish ?_
              dsimp only [vals, Arg.val]
              refine ⟨regs, regs1, live, rm, outXs'.take tn, lcap, aVal <<< bVal,
                LkNatPairMem a b aVal bVal ⋆ R, hgeom1, hlpNe, hlpMod, hlpNone,
                by rw [htkLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64],
                by rw [htkLen]; omega, by rw [htkLen]; omega, hlcapLe, hvalOut, hm2Closed, ?_⟩
              intro p m' hout; dsimp only [wp]; exact hQ p m' hout

private theorem lk_nat_shr_mpz_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hShr : Γ.Has "bn_shr" bnShrSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt pool a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (aVal bVal : Nat) (R : Mem 64 → Prop)
    (hgtA : lkMaxSmallNat < aVal) (hbLe : bVal ≤ lkMaxSmallNat)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m)
    (hQ : ∀ p m', LkNatOutMaybeOom rt regs live rm (aVal >>> bVal) p
      (LkNatPairMem a b aVal bVal ⋆ R) m' → Q (p, ()) m') :
    Func.wp Γ lk_nat_shr.body (rt, pool, a, b, ()) m Q X := by
  have hDisj := lkNatPairMem_mpz_scalar_disj hgtA hbLe (sep_cast hm (by ac_rfl) :
    (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
  obtain ⟨hbEq, hbSc, hbUnbox, hmNoB⟩ := lkNatMem_scalar_props (o := b) hbLe
    (sep_cast hDisj (by ac_rfl) : (LkNatMem b bVal ⋆
      (LkNatMem a aVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
  obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hszA, hlenMaxA, hposA, htopA,
    hvalA, hmA⟩ := lkNatMem_mpz_props hgtA (sep_cast hmNoB (by ac_rfl) :
      (LkNatMem a aVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
  have haNe1 : a ≠ 1#64 := mpz_ne_one_of_not_scalar haSc
  have hsa : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
  have hsb : (b &&& 1#64) = 1#64 := and_one_eq_one_of_scalar hbSc
  have hshToNat : (b >>> OfNat.ofNat 1).toNat = bVal := bv64_shr1_toNat hbUnbox
  let sh : BitVec 64 := b >>> OfNat.ofNat 1
  let ws : BitVec 64 := sh >>> OfNat.ofNat 6
  let bs : BitVec 64 := sh &&& 63#64
  have hwsToNat : ws.toNat = bVal / 64 := by rw [bv64_div64_toNat, hshToNat]
  have hbsToNat : bs.toNat = bVal % 64 := by rw [bv64_mod64_toNat, hshToNat]
  have hbsLt64 : bs.toNat < 64 := by omega
  have hdivMod : 64 * ws.toNat + bs.toNat = bVal := by omega
  have hna64 : (msA.setWidth 64).toNat = lsA.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
  have closePair : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
      (LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
       cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
       region (a + 24#64) (eA.cap - 24) ⋆ array64 mdA lsA ⋆
       region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆ G) m' →
      (LkNatPairMem a b aVal bVal ⋆ G) m' := by
    intro G m' hm'
    have h1 := lkNatMem_of_mpz hgtA haSc hpayA hwfA hmdA hszA hlenMaxA hposA htopA hvalA (R := G)
      (m := m') (by unfold LkHeapObj.atPtr; rw [hpayA]; unfold LkObjPayload.atPtr
                    simp only [hmdA, ↓reduceIte]; framecalc using hm')
    have h2 := lkNatMem_of_scalar hbLe hbEq (R := LkNatMem a aVal ⋆ G) h1
    exact sep_mono (fun _ h => Or.inr h) (sep_cast h2 (by ac_rfl))
  unfold LkHeapObj.atPtr at hmA; rw [hpayA] at hmA
  unfold LkObjPayload.atPtr at hmA; simp only [hmdA, ↓reduceIte] at hmA
  dsimp only [Func.wp, lk_nat_shr, lk_nat_shr_body]
  sym =>
    fsteps
    · ftactic =>
        have hwsGe : lsA.length ≤ ws.toNat := by
          have h1 : (msA.setWidth 64).toNat ≤ ws.toNat := by dsimp [ws, sh]; c0_grind
          rwa [hna64] at h1
        have hltPow : aVal < 2 ^ bVal := by
          have h1 : aVal < 2 ^ (64 * lsA.length) := hvalA ▸ limbsVal_lt_pow lsA
          exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right Nat.two_pos (by omega))
        have hshr0 : aVal >>> bVal = 0 := by
          rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hltPow
        refine Or.inr ?_
        unfold LkNatOut; rw [hshr0]
        simp only [show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; decide, ↓reduceIte]
        exact ⟨lkBox_zero_eq_one.symm, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
    · ftactic =>
        exfalso
        have hwsLt : ws.toNat < lsA.length := by
          have h1 : ws.toNat < (msA.setWidth 64).toNat := by dsimp [ws, sh]; c0_grind
          rwa [hna64] at h1
        have hsub : (msA.setWidth 64 - ws).toNat = lsA.length - ws.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hna64]; omega)), hna64]
        have hgt : 0x0FFFFFFF < (msA.setWidth 64 - ws).toNat := by dsimp [ws, sh]; c0_grind
        rw [hsub] at hgt; unfold lkMaxMpzLimbs at hlenMaxA; omega
    · ftactic =>
        have hwsLt : ws.toNat < lsA.length := by
          have h1 : ws.toNat < (msA.setWidth 64).toNat := by dsimp [ws, sh]; c0_grind
          rwa [hna64] at h1
        let outN := lsA.length - ws.toNat
        have houtSub : (msA.setWidth 64 - ws).toNat = outN := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hna64]; omega)), hna64]
        have houtMax : outN < lkMaxMpzLimbs := by unfold lkMaxMpzLimbs at hlenMaxA ⊢; omega
        have hshl3 : ((msA.setWidth 64 - ws) <<< (3 : BitVec 64)).toNat = outN * 8 := by
          rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, houtSub,
            show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
            show (2 : Nat) ^ 3 = 8 from rfl,
            Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at houtMax; omega)]
        refine wp_call_spec hMalloc ?_
        dsimp only [vals, Arg.val]
        refine ⟨regs, live,
          lkRtMetaMem rt rm ⋆ LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆
          cell (t := i32) (a + 8#64) maA ⋆ cell (t := i32) (a + 12#64) msA ⋆
          cell64 (a + 16#64) mdA ⋆ region (a + 24#64) (eA.cap - 24) ⋆
          array64 mdA lsA ⋆
          region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆ R,
          by framecalc using hmA, ?_⟩
        rintro lp m1 (⟨rfl, _, hm1⟩ |
          ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
        · sym =>
            fsteps
            ftactic =>
              have h1 := closePair (m' := m1)
                (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) (by framecalc using hm1)
              exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast h1 (by ac_rfl)⟩
        · change ((msA.setWidth 64 - ws) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
          rw [hshl3] at hlcapGe
          have hlcapLe : lcap ≤ 2 ^ 64 := by omega
          obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
              (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
               LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
               cell (t := i32) (a + 12#64) msA ⋆ region (a + 24#64) (eA.cap - 24) ⋆
               region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆ R) :=
            ⟨_, rfl⟩
          have hm1r : (region lp lcap ⋆ (cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest)) m1 := by
            rw [hRestEq]; framecalc using hm1
          clear hm1 hmA
          obtain ⟨dstXs, hdstLen, hm1a⟩ :=
            region_split_array64 (p := lp) (n := outN) (cap := lcap)
              (R := cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest) hlcapGe hlcapLe hm1r
          clear hm1r
          sym =>
            fsteps
            ftactic =>
              refine wp_call_spec hShr ?_
              dsimp only [vals, Arg.val]
              refine ⟨lsA, dstXs,
                region (lp + BitVec.ofNat 64 (outN * 8)) (lcap - outN * 8) ⋆
                cell64 (a + 16#64) mdA ⋆ Rest,
                by rw [hna64]; exact Nat.le_refl _, hbsLt64,
                Or.inr (by rw [hna64, hdstLen]; exact Nat.le_refl _),
                by framecalc using hm1a, ?_⟩
              intro outXs' m2 houtLen' htnLe hvalOut hm2
              have hresEq : limbsVal (lsA.take (msA.setWidth 64).toNat) >>>
                  (64 * (b >>> OfNat.ofNat 1 >>> OfNat.ofNat 6).toNat +
                    (b >>> OfNat.ofNat 1 &&& 63).toNat) = aVal >>> bVal := by
                change limbsVal (lsA.take (msA.setWidth 64).toNat) >>>
                  (64 * ws.toNat + bs.toNat) = aVal >>> bVal
                rw [hna64, List.take_length, hvalA, hdivMod]
              rw [hresEq] at htnLe hvalOut ⊢
              let tn := limbLenNat (aVal >>> bVal)
              have houtN : outXs'.length = outN := houtLen'.trans hdstLen
              have htnLeOut : tn ≤ outN := by rw [hdstLen] at htnLe; exact htnLe
              have htnLt64 : tn < 2 ^ 64 := by unfold lkMaxMpzLimbs at houtMax; omega
              have hm2Shr := array64_shrink_prefix (p := lp) (xs := outXs') (k := tn) (cap := lcap)
                (R := array64 mdA lsA ⋆ cell64 (a + 16#64) mdA ⋆ Rest) (m := m2)
                (by omega) (by rw [houtN]; exact hlcapGe) hlcapLe
                (by rw [houtN]; framecalc using hm2)
              rw [hRestEq] at hm2Shr
              have htkLen : (outXs'.take tn).length = tn := List.length_take_of_le (by omega)
              have hm2Closed : (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                  lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                  region (lp + BitVec.ofNat 64 ((outXs'.take tn).length * 8))
                    (lcap - (outXs'.take tn).length * 8) ⋆
                  (LkNatPairMem a b aVal bVal ⋆ R)) m2 := by
                have h1 := closePair (m' := m2)
                  (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                    lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                    region (lp + BitVec.ofNat 64 (tn * 8)) (lcap - tn * 8) ⋆ R)
                  (by framecalc using hm2Shr)
                rw [htkLen]; framecalc using h1
              refine wp_call_spec hFinish ?_
              dsimp only [vals, Arg.val]
              refine ⟨regs, regs1, live, rm, outXs'.take tn, lcap, aVal >>> bVal,
                LkNatPairMem a b aVal bVal ⋆ R, hgeom1, hlpNe, hlpMod, hlpNone,
                by rw [htkLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64],
                by rw [htkLen]; omega, by rw [htkLen]; omega, hlcapLe, hvalOut, hm2Closed, ?_⟩
              intro p m' hout; dsimp only [wp]; exact hQ p m' (Or.inr hout)

public section

theorem lk_nat_shl_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hZero : Γ.Has "bn_zero" bnZeroSpec)
    (hShl : Γ.Has "bn_shl" bnShlSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatShlSpec xs m Q X → Func.wp Γ lk_nat_shl.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, R, hm, hQ⟩
  by_cases ha0 : aVal = 0
  · subst ha0
    have ha1 : a = 1#64 := lkNatPairMem_a_zero (sep_pair_front hm)
    dsimp only [Func.wp, lk_nat_shl, lk_nat_shl_body]
    sym =>
      fsteps
      ftactic =>
        unfold LkNatOut; simp only [Nat.zero_shiftLeft,
          show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; decide, ↓reduceIte]
        exact ⟨lkBox_zero_eq_one.symm, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
  · have haPos : 0 < aVal := Nat.pos_of_ne_zero ha0
    have haNe1 : a ≠ 1#64 := lkNatPairMem_a_pos_ne_one haPos (sep_pair_front hm)
    by_cases hbLe : bVal ≤ lkMaxSmallNat
    · by_cases hbU32 : bVal ≤ 0xFFFFFFFF
      · by_cases haLe : aVal ≤ lkMaxSmallNat
        · exact lk_nat_shl_sc_wp Γ hMalloc hZero hFinish rt pool a b m Q X regs live rm
            aVal bVal R haPos haLe hbU32 hm hQ
        · exact lk_nat_shl_mpz_wp Γ hMalloc hShl hFinish rt pool a b m Q X regs live rm
            aVal bVal R (Nat.lt_of_not_le haLe) hbU32 hm hQ
      · obtain ⟨hbSc, hbUnbox⟩ := lkNatPairMem_b_scalar_props hbLe (sep_pair_front hm)
        have hsb : (b &&& 1#64) = 1#64 := and_one_eq_one_of_scalar hbSc
        have hshToNat : (b >>> (1 : BitVec 64)).toNat = bVal := bv64_shr1_toNat hbUnbox
        have hgtSh : (0xFFFFFFFF : Nat) < (b >>> (1 : BitVec 64)).toNat := by omega
        have hgtRes : lkMaxSmallNat < aVal <<< bVal := shl_gt_small_of_ge63 haPos (by omega)
        dsimp only [Func.wp, lk_nat_shl, lk_nat_shl_body]
        sym =>
          fsteps
          ftactic =>
            unfold LkNatOut; simp only [show ¬ aVal <<< bVal ≤ lkMaxSmallNat by omega, ↓reduceIte]
            exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
    · have hgtB : lkMaxSmallNat < bVal := Nat.lt_of_not_le hbLe
      have hbSc := (lkNatPairMem_b_mpz_props hgtB (sep_pair_front hm)).1
      have hsb : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar hbSc
      have hgtRes : lkMaxSmallNat < aVal <<< bVal :=
        shl_gt_small_of_ge63 haPos (by unfold lkMaxSmallNat at hgtB; omega)
      dsimp only [Func.wp, lk_nat_shl, lk_nat_shl_body]
      sym =>
        fsteps
        ftactic =>
          unfold LkNatOut; simp only [show ¬ aVal <<< bVal ≤ lkMaxSmallNat by omega, ↓reduceIte]
          exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩

theorem lk_nat_shr_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hShr : Γ.Has "bn_shr" bnShrSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatShrSpec xs m Q X → Func.wp Γ lk_nat_shr.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, R, hm, hQ⟩
  by_cases ha0 : aVal = 0
  · subst ha0
    have ha1 : a = 1#64 := lkNatPairMem_a_zero (sep_pair_front hm)
    dsimp only [Func.wp, lk_nat_shr, lk_nat_shr_body]
    sym =>
      fsteps
      ftactic =>
        refine Or.inr ?_
        unfold LkNatOut; simp only [Nat.zero_shiftRight,
          show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; decide, ↓reduceIte]
        exact ⟨lkBox_zero_eq_one.symm, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
  · have haPos : 0 < aVal := Nat.pos_of_ne_zero ha0
    have haNe1 : a ≠ 1#64 := lkNatPairMem_a_pos_ne_one haPos (sep_pair_front hm)
    by_cases hbLe : bVal ≤ lkMaxSmallNat
    · by_cases haLe : aVal ≤ lkMaxSmallNat
      · obtain ⟨haSc, haUnbox, hbSc, hbUnbox⟩ :=
          lkNatPairMem_both_scalar haLe hbLe (sep_pair_front hm)
        have hsa : (a &&& 1#64) = 1#64 := and_one_eq_one_of_scalar haSc
        have hsb : (b &&& 1#64) = 1#64 := and_one_eq_one_of_scalar hbSc
        have huaToNat : (a >>> (1 : BitVec 64)).toNat = aVal := bv64_shr1_toNat haUnbox
        have hshToNat : (b >>> (1 : BitVec 64)).toNat = bVal := bv64_shr1_toNat hbUnbox
        dsimp only [Func.wp, lk_nat_shr, lk_nat_shr_body]
        sym =>
          fsteps
          · ftactic =>
              have hge64 : 64 ≤ bVal := by
                have h1 : 64 ≤ (b >>> (1 : BitVec 64)).toNat := by c0_grind
                omega
              have hltPow : aVal < 2 ^ bVal :=
                Nat.lt_of_lt_of_le (by unfold lkMaxSmallNat at haLe; omega : aVal < 2 ^ 63)
                  (Nat.pow_le_pow_right Nat.two_pos (by omega))
              have hshr0 : aVal >>> bVal = 0 := by
                rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hltPow
              refine Or.inr ?_
              unfold LkNatOut; rw [hshr0]
              simp only [show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; decide, ↓reduceIte]
              exact ⟨lkBox_zero_eq_one.symm, regs, sameRegionsGeom_refl regs,
                sep_cast hm (by ac_rfl)⟩
          · ftactic =>
              have hlt64 : bVal < 64 := by
                have h1 : (b >>> (1 : BitVec 64)).toNat < 64 := by c0_grind
                omega
              have hshrLe : aVal >>> bVal ≤ lkMaxSmallNat :=
                Nat.le_trans (Nat.shiftRight_le aVal bVal) haLe
              have hbvEq : (a >>> (1 : BitVec 64)) >>> ((b >>> (1 : BitVec 64)).toNat % 64) =
                  BitVec.ofNat 64 (aVal >>> bVal) := by
                apply BitVec.eq_of_toNat_eq
                rw [Nat.mod_eq_of_lt (by omega : (b >>> (1 : BitVec 64)).toNat < 64),
                  BitVec.toNat_ushiftRight, huaToNat, hshToNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hshrLe; omega)]
              refine Or.inr ?_
              unfold LkNatOut; simp only [hshrLe, ↓reduceIte]
              refine ⟨by change (((a >>> (1 : BitVec 64)) >>>
                           ((b >>> (1 : BitVec 64)).toNat % 64)) <<< (1 : BitVec 64)) ||| 1#64 = _
                         rw [hbvEq]; exact lkBox_eq_shl1 _,
                regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
      · exact lk_nat_shr_mpz_wp Γ hMalloc hShr hFinish rt pool a b m Q X regs live rm
          aVal bVal R (Nat.lt_of_not_le haLe) hbLe hm hQ
    · have hgtB : lkMaxSmallNat < bVal := Nat.lt_of_not_le hbLe
      obtain ⟨hbSc, hltPow⟩ := lkNatPairMem_b_mpz_props hgtB (sep_pair_front hm)
      have hsb : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar hbSc
      have hshr0 : aVal >>> bVal = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hltPow
      dsimp only [Func.wp, lk_nat_shr, lk_nat_shr_body]
      sym =>
        fsteps
        ftactic =>
          refine Or.inr ?_
          unfold LkNatOut; rw [hshr0]
          simp only [show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; decide, ↓reduceIte]
          exact ⟨lkBox_zero_eq_one.symm, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge3
