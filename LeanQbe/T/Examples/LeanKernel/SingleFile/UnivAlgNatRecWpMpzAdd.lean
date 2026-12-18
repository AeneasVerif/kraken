/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 View-Preserving MPZ Arithmetic WPs: `succ`, `add`, `sub`, & `mul`
(`SingleFile/UnivAlgNatRecWpMpzAdd`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) shard proving exact `lkNatViewMem` /
`lkNatPairViewMem` compiled C0 WPs for:
- `lk_mpz_add_u64.body`, `lk_mpz_add_mpz.body`, `lk_nat_succ.body`, `lk_nat_add.body`,
  `lk_nat_sub.body` (preserving every input `LkHeapObj` header/capacity/slack verbatim in the caller
  frame, supporting BOTH aliased `a = b` and disjoint `a ≠ b` operands!),
- Direct `LkTwoZoneExtInv` + `LkFreshMpzStep` lifts for `lk_nat_succ`, `lk_nat_add`, `lk_nat_sub`,
  and `lk_nat_mul` (reusing `lkNatMulSpec` verbatim!).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Std.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgNatRecWpMpzAdd leaked arch imports: {arch.toList}"

/-! ## 1. Private Arithmetic, BitVec, & View Helpers -/

private theorem wp_call_spec_ma {Γ : Env} {fn : String} {as bs rs : List Ty}
    {S : Spec as bs} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hhas : Γ.Has fn S)
    (hpre : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call (as := as) (bs := bs) fn args k) m :=
  wp_call_of_spec args k (hhas _ m _ X hpre)

private theorem lkNatOut_mono_ma {rt : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {rm : LkRtMeta} {resVal : Nat} {p : BitVec 64} {F1 F2 : Mem 64 → Prop} {m' : Mem 64}
    (hF : ∀ m, F1 m → F2 m) (h : LkNatOut rt regs live rm resVal p F1 m') :
    LkNatOut rt regs live rm resVal p F2 m' := by
  unfold LkNatOut at h ⊢
  by_cases hsm : resVal ≤ lkMaxSmallNat
  · simp only [hsm, ↓reduceIte] at h ⊢
    rcases h with ⟨hp, regs', hgeom, hm⟩
    exact ⟨hp, regs', hgeom, by
      have h1 := sep_mono hF (by fperm hm : (F1 ⋆ _) m'); fperm h1⟩
  · simp only [hsm, ↓reduceIte] at h ⊢
    rcases h with ⟨hp, regs', hgeom, hm⟩ |
      ⟨regs', lp, ls, lc, zc, hg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hm⟩
    · exact Or.inl ⟨hp, regs', hgeom, by
        have h1 := sep_mono hF (by fperm hm : (F1 ⋆ _) m'); fperm h1⟩
    · exact Or.inr ⟨regs', lp, ls, lc, zc, hg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
        h13, h14, by have h1 := sep_mono hF (by fperm hm : (F1 ⋆ _) m'); fperm h1⟩

private theorem sep_or_l_ma {P1 P2 Q : Mem 64 → Prop} {m : Mem 64} :
    ((fun m0 => P1 m0 ∨ P2 m0) ⋆ Q) m → (P1 ⋆ Q) m ∨ (P2 ⋆ Q) m := by
  intro h; rcases sep_iff.mp h with ⟨m1, m2, hu, hd, h1 | h2, hq⟩
  · exact Or.inl (sep_iff.mpr ⟨m1, m2, hu, hd, h1, hq⟩)
  · exact Or.inr (sep_iff.mpr ⟨m1, m2, hu, hd, h2, hq⟩)

private theorem bv64_shr1_toNat_ma {o : BitVec 64} {n : Nat} (h : (lkUnbox o).toNat = n) :
    (o >>> (1 : BitVec 64)).toNat = n := h

private theorem and_one_eq_zero_of_not_scalar_ma {o : BitVec 64} (h : isTaggedScalar o = false) :
    (o &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq o).mp h

private theorem lkBox_eq_shl1_ma (n : BitVec 64) : (n <<< (1 : BitVec 64)) ||| 1#64 = lkBox n :=
  rfl

private theorem lkNatView_scalar_props_ma {o : BitVec 64} {n : Nat}
    (hwf : lkNatViewWf o n none) :
    n ≤ lkMaxSmallNat ∧ isTaggedScalar o = true ∧ (lkUnbox o).toNat = n := by
  obtain ⟨hle, rfl⟩ := hwf
  have hbv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
  exact ⟨hle, isTaggedScalar_lkBox _, by rw [lkBox_unbox_small _ (by rw [hbv]; exact hle), hbv]⟩

private theorem limbsVal_singleton_ma (v : BitVec 64) : limbsVal [v] = v.toNat := by
  simp [limbsVal]

private theorem limbLenNat_singleton_ne_zero_ma {v : BitVec 64} (hv : v ≠ 0#64) :
    limbLenNat v.toNat = 1 := by
  have h := limbLenNat_eq_of_nonzero_last (xs := [v]) (by simp) (by simpa using hv)
  simpa [limbsVal] using h.symm

private theorem limbsVal_take_zero_ma (xs : List (BitVec 64)) : limbsVal (xs.take 0) = 0 := rfl

private theorem limbsVal_take_succ_ma {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) :
    limbsVal (xs.take (i + 1)) = limbsVal (xs.take i) + (xs[i]'hi).toNat * 2 ^ (64 * i) := by
  rw [List.take_succ_eq_append_getElem hi, limbsVal_append, List.length_take_of_le (by omega)]
  simp [limbsVal, Nat.mul_comm]

private theorem limbsVal_take_set_succ_ma (xs : List (BitVec 64)) {i : Nat} (v : BitVec 64)
    (hi : i < xs.length) :
    limbsVal ((xs.set i v).take (i + 1)) = limbsVal (xs.take i) + v.toNat * 2 ^ (64 * i) := by
  have hi' : i < (xs.set i v).length := by simp [hi]
  rw [limbsVal_take_succ_ma hi', List.getElem_set_self, List.take_set_of_le (Nat.le_refl i)]

private theorem limbsVal_set_top_ma {xs : List (BitVec 64)} {n : Nat} {c : Bool} {rhs : Nat}
    (hlen : xs.length = n + 1)
    (hinv : limbsVal (xs.take n) + (if c then 1 else 0) * 2 ^ (64 * n) = rhs) :
    limbsVal (xs.set n (BitVec.ofNat 64 c.toNat)) = rhs := by
  have hlen' : (xs.set n (BitVec.ofNat 64 c.toNat)).length = n + 1 := by simp [hlen]
  rw [← List.take_length (l := xs.set n (BitVec.ofNat 64 c.toNat)), hlen',
    limbsVal_take_set_succ_ma xs _ (by omega)]
  have hc : (BitVec.ofNat 64 c.toNat).toNat = if c then 1 else 0 := by cases c <;> decide
  rw [hc]; exact hinv

private theorem addc_toNat_ma (x y : BitVec 64) (c : Bool) :
    (x + y + BitVec.ofNat 64 c.toNat).toNat +
      (if decide (2 ^ 64 ≤ x.toNat + y.toNat + c.toNat) then 1 else 0) * 2 ^ 64 =
    x.toNat + y.toNat + (if c then 1 else 0) := by
  have hx := x.isLt; have hy := y.isLt
  cases c
  · simp only [Bool.toNat_false, BitVec.add_zero, Nat.add_zero,
      Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add]
    by_cases hov : 2 ^ 64 ≤ x.toNat + y.toNat
    · simp only [hov, decide_true, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod hov, Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [hov, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [Bool.toNat_true, ↓reduceIte, BitVec.toNat_add,
      show (1#64 : BitVec 64).toNat = 1 from rfl]
    by_cases hxy : x.toNat + y.toNat < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hxy]
      by_cases hov : 2 ^ 64 ≤ x.toNat + y.toNat + 1
      · simp only [hov, decide_true, ↓reduceIte]
        have heq : x.toNat + y.toNat + 1 = 2 ^ 64 := by omega
        rw [heq, Nat.mod_self]
      · simp only [hov, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mul, Nat.add_zero]
    · have hov : 2 ^ 64 ≤ x.toNat + y.toNat + 1 := by omega
      simp only [hov, decide_true, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod (by omega : 2 ^ 64 ≤ x.toNat + y.toNat),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem addc_limbs_step_ma {outP aP bP i : Nat} {carry : Bool} {va vb vs : Nat}
    {ci : Bool}
    (hprev : outP + (if carry then 1 else 0) * 2 ^ (64 * i) = aP + bP)
    (hadd : vs + (if ci then 1 else 0) * 2 ^ 64 = va + vb + (if carry then 1 else 0)) :
    (outP + vs * 2 ^ (64 * i)) + (if ci then 1 else 0) * 2 ^ (64 * (i + 1)) =
      (aP + va * 2 ^ (64 * i)) + (bP + vb * 2 ^ (64 * i)) := by
  have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
  rw [hpow]
  have hmul : (vs + (if ci then 1 else 0) * 2 ^ 64) * 2 ^ (64 * i) =
      (va + vb + (if carry then 1 else 0)) * 2 ^ (64 * i) := congrArg (· * 2 ^ (64 * i)) hadd
  simp only [Nat.add_mul, Nat.mul_assoc] at hmul
  omega

private theorem list_set_last_split_ma {xs : List (BitVec 64)} {n : Nat} {v : BitVec 64}
    (hlen : xs.length = n + 1) : xs.set n v = xs.take n ++ [v] := by
  have hset : ∀ (l : List (BitVec 64)) (k : Nat),
      k < l.length → l.set k v = l.take k ++ v :: l.drop (k + 1) := by
    intro l; induction l with
    | nil => intro _ h; simp at h
    | cons y ys ih =>
      intro k hk; cases k with
      | zero => rfl
      | succ j =>
        simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        exact congrArg (y :: ·) (ih j (by simp at hk; omega))
  rw [hset xs n (by omega), List.drop_eq_nil_of_le (by omega)]

private theorem limbLenNat_le_of_lt_pow64 {x k : Nat} (h : x < 2 ^ (64 * k)) :
    limbLenNat x ≤ k := by
  unfold limbLenNat
  by_cases hx0 : x = 0
  · simp [hx0]
  · simp only [hx0, ↓reduceIte]
    have hlog : x.log2 < 64 * k := (Nat.log2_lt hx0).mpr h
    omega

private theorem log2_mono_ma {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha0 : a = 0
  · subst ha0; exact Nat.zero_le _
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha0) h)

private theorem limbLenNat_mono_ma {a b : Nat} (h : a ≤ b) : limbLenNat a ≤ limbLenNat b := by
  unfold limbLenNat
  by_cases ha0 : a = 0
  · simp [ha0]
  · have hb0 : b ≠ 0 := by omega
    simp only [ha0, hb0, ↓reduceIte]
    have hlog : a.log2 ≤ b.log2 := log2_mono_ma h
    omega

private theorem limbLenNat_add_le_max_succ {a b : Nat} :
    limbLenNat (a + b) ≤ max (limbLenNat a) (limbLenNat b) + 1 := by
  let m := max a b
  have hm_a : a ≤ m := Nat.le_max_left a b
  have hm_b : b ≤ m := Nat.le_max_right a b
  by_cases hm0 : m = 0
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    simp [ha0, hb0, limbLenNat]
  · have hsum0 : a + b ≠ 0 := by omega
    have hsumLe : a + b ≤ 2 * m := by omega
    have hlog1 : (a + b).log2 ≤ (2 * m).log2 := log2_mono_ma hsumLe
    have hlog2 : (2 * m).log2 = m.log2 + 1 := by
      have hpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hge : 2 ≤ 2 * m := by omega
      rw [Nat.log2_def, ite_eq_left hge, show 2 * m / 2 = m by omega]
    have hlimM : limbLenNat m = max (limbLenNat a) (limbLenNat b) := by
      by_cases hab : a ≤ b
      · have hmb : m = b := Nat.max_eq_right hab
        rw [hmb]; exact (Nat.max_eq_right (limbLenNat_mono_ma hab)).symm
      · have hma : m = a := Nat.max_eq_left (by omega)
        rw [hma]; exact (Nat.max_eq_left (limbLenNat_mono_ma (by omega))).symm
    rw [← hlimM]; unfold limbLenNat; simp only [hsum0, hm0, ↓reduceIte]; omega

private theorem limbLenNat_of_liveNat {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (hmpz : LkHeapMpzBoundWf H) (hn : LiveNatIn H p n) : limbLenNat n < lkMaxMpzLimbs := by
  rcases hn with (⟨hle, _⟩ | ⟨_, e, ma, ms, md, ls, lc, ho, _, hpay, _, _, hpos, htop, hval⟩) |
      ⟨_, _, _, _, hp, _⟩
  · have h1 : limbLenNat n ≤ 1 :=
      limbLenNat_le_of_lt_pow64 (by unfold lkMaxSmallNat at hle; omega)
    unfold lkMaxMpzLimbs; omega
  · have hlen := limbLenNat_eq_of_nonzero_last hpos htop
    rw [hval] at hlen; rw [← hlen]; exact hmpz p e ma ms md ls lc ho hpay
  · cases hp

private theorem lk_shrink_finish_wp_ma {Γ : Env}
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    {rt lp : BitVec 64} {regs regs1 : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {outXs : List (BitVec 64)} {lcap resVal : Nat} {Rpair : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hgeom : SameRegionsGeom regs regs1) (hlpNe : lp ≠ 0#64) (hlpMod : lp.toNat % 16 = 0)
    (hlpNone : live lp = none) (htnLe : limbLenNat resVal ≤ outXs.length)
    (htnMax : limbLenNat resVal ≤ lkMaxMpzLimbs) (hlcapGe : outXs.length * 8 ≤ lcap)
    (hlcapLe : lcap ≤ 2 ^ 64) (hval : limbsVal (outXs.take (limbLenNat resVal)) = resVal)
    (hm : (array64 lp outXs ⋆ region (lp + BitVec.ofNat 64 (outXs.length * 8))
      (lcap - outXs.length * 8) ⋆ (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
        lkRtMetaMem rt rm ⋆ Rpair)) m)
    (hQ : ∀ p m', LkNatOut rt regs live rm resVal p Rpair m' → wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_finish_mpz_limbs"
      (Arg.var rt, Arg.var lp, Arg.var (BitVec.ofNat 64 (limbLenNat resVal)), ()) k) m := by
  have hshr := array64_shrink_prefix htnLe hlcapGe hlcapLe hm
  have htkL : (outXs.take (limbLenNat resVal)).length = limbLenNat resVal :=
    List.length_take_of_le htnLe
  have hkTo : (BitVec.ofNat 64 (limbLenNat resVal)).toNat = limbLenNat resVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at htnMax; omega)]
  refine wp_call_spec_ma hFinish ?_; dsimp only [vals, Arg.val]
  exact ⟨regs, regs1, live, rm, outXs.take (limbLenNat resVal), lcap, resVal, Rpair,
    hgeom, hlpNe, hlpMod, hlpNone, by rw [hkTo, htkL], by rw [htkL]; exact htnMax,
    by rw [htkL]; omega, hlcapLe, hval, by rw [htkL]; framecalc using hshr,
    fun p m' hout => hQ p m' hout⟩

public section

/-! ## 2. Exact View-Preserving Specifications (`add_u64`, `add_mpz`, `succ`, `add`, `sub`) -/

/-- Exact `lkNatViewMem`-preserving spec for `lk_mpz_add_u64(rt, a, v)`. -/
@[expose] def lkMpzAddU64ViewSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, a, v, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal : Nat)
      (ms : BitVec 32) (md : BitVec 64) (ls : List (BitVec 64)) (R : Mem 64 → Prop),
      lkNatViewBoundWf a aVal (some (ms, md, ls)) ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatViewMem a (some (ms, md, ls)) ⋆ R) m ∧
      ∀ p m',
        LkNatOut rt regs live rm (aVal + v.toNat) p (lkNatViewMem a (some (ms, md, ls)) ⋆ R) m' →
        Q (p, ()) m'

/-- Exact `lkNatPairViewMem`-preserving spec for `lk_mpz_add_mpz(rt, a, b)` (both aliased &
disjoint). -/
@[expose] def lkMpzAddMpzViewSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
      (msA msB : BitVec 32) (mdA mdB : BitVec 64) (lsA lsB : List (BitVec 64))
      (R : Mem 64 → Prop),
      lkNatViewBoundWf a aVal (some (msA, mdA, lsA)) ∧
      lkNatViewBoundWf b bVal (some (msB, mdB, lsB)) ∧
      limbLenNat bVal ≤ limbLenNat aVal ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ R) m ∧
      ∀ p m',
        LkNatOut rt regs live rm (aVal + bVal) p
          (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ R) m' →
        Q (p, ()) m'

/-- Exact `lkNatViewMem`-preserving spec for `lk_nat_succ(rt, pool, a)`. -/
@[expose] def lkNatSuccViewSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, _pool, a, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal : Nat)
      (va : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundWf a aVal va ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatViewMem a va ⋆ R) m ∧
      ∀ p m', LkNatOut rt regs live rm (aVal + 1) p (lkNatViewMem a va ⋆ R) m' → Q (p, ()) m'

/-- Exact `lkNatPairViewMem`-preserving spec for `lk_nat_add(rt, pool, a, b)`. -/
@[expose] def lkNatAddViewSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
      (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundWf a aVal va ∧ lkNatViewBoundWf b bVal vb ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      ∀ p m',
        LkNatOut rt regs live rm (aVal + bVal) p (lkNatPairViewMem a b va vb ⋆ R) m' →
        Q (p, ()) m'

/-- Exact `lkNatPairViewMem`-preserving spec for `lk_nat_sub(rt, pool, a, b)` (both scalar &
arbitrary-precision subtrahends, aliased & disjoint). -/
@[expose] def lkNatSubViewSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
      (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundWf a aVal va ∧ lkNatViewBoundWf b bVal vb ∧
      (∃ Rble, (LkNatPairMem a b aVal bVal ⋆ Rble) m) ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      ∀ p m',
        LkNatOutOom rt regs live rm (aVal - bVal) p (lkNatPairViewMem a b va vb ⋆ R) m' →
        Q (p, ()) m'

theorem lkMpzAddU64ViewSpec_xfree : lkMpzAddU64ViewSpec.XFree := by xfree
theorem lkMpzAddMpzViewSpec_xfree : lkMpzAddMpzViewSpec.XFree := by xfree
theorem lkNatSuccViewSpec_xfree : lkNatSuccViewSpec.XFree := by xfree
theorem lkNatAddViewSpec_xfree : lkNatAddViewSpec.XFree := by xfree
theorem lkNatSubViewSpec_xfree : lkNatSubViewSpec.XFree := by xfree

/-! ## 3. Real Compiled C0 WPs (`lk_mpz_add_u64`, `lk_mpz_add_mpz`, `lk_nat_succ`, `add`, `sub`) -/

theorem lk_mpz_add_u64_view_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkMpzAddU64ViewSpec xs m Q X → Func.wp Γ lk_mpz_add_u64.body xs m Q X := by
  rintro ⟨rt, a, v, ⟨⟩⟩ m Q X
    ⟨regs, live, rm, aVal, msA, mdA, lsA, R, ⟨⟨hgtA, _, _, hszA, hposA, _, hvalA⟩, hlenMaxA⟩,
     hm, hQ⟩
  dsimp only [Func.wp, lk_mpz_add_u64, lk_mpz_add_u64_body]
  dsimp only [lkNatViewMem] at hm
  have hna64 : (msA.setWidth 64).toNat = lsA.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
  have hnaNe0 : msA.setWidth 64 ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hna64] at this; change lsA.length = 0 at this; omega
  have hna1ToNat : (msA.setWidth 64 + 1#64).toNat = lsA.length + 1 := by
    rw [BitVec.toNat_add, hna64, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have hshl3 : ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat = (lsA.length + 1) * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hna1ToNat,
      show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have hnotSmallSum : ¬ aVal + v.toNat ≤ lkMaxSmallNat := by omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        exfalso; have : (0x0FFFFFFF : Nat) ≤ (msA.setWidth 64).toNat := by c0_grind
        rw [hna64] at this; unfold lkMaxMpzLimbs at hlenMaxA; omega
    · ftactic =>
        refine wp_call_spec_ma hMalloc ?_; dsimp only [vals, Arg.val]
        refine ⟨regs, live,
          lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
          array64 mdA lsA ⋆ R, by fperm hm, ?_⟩
        rintro lp m1 (⟨rfl, _, hm1⟩ |
          ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
        · sym => fsteps; ftactic =>
            unfold LkNatOut; simp only [hnotSmallSum, ↓reduceIte]
            exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by
              dsimp only [lkNatViewMem]; fperm hm1⟩
        · change ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
          rw [hshl3] at hlcapGe
          have hlcapLe : lcap ≤ 2 ^ 64 := by omega
          obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
              (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
               cell (t := i32) (a + 12#64) msA ⋆ R) := ⟨_, rfl⟩
          have hm1r : (region lp lcap ⋆ (cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest)) m1 := by
            rw [hRestEq]; fperm hm1
          clear hm1 hm
          obtain ⟨dstXs, hdstLen, hm1a⟩ :=
            region_split_array64 (p := lp) (n := lsA.length + 1) (cap := lcap)
              (R := cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest) hlcapGe hlcapLe hm1r
          clear hm1r
          obtain ⟨Frame, hFrameEq⟩ : ∃ Frame : Mem 64 → Prop, Frame =
              (array64 mdA lsA ⋆
               (region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                  (lcap - (lsA.length + 1) * 8) ⋆
                cell64 (a + 16#64) mdA ⋆ Rest)) := ⟨_, rfl⟩
          have h0LtDst : 0 < dstXs.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m2 pk0 hpk0 hpk0Len hm2
              change wp _ _ _ (.group _ _) _
              let s0 := (lsA[0]'hposA) + v + BitVec.ofNat 64 false.toNat
              let c0 := decide (2 ^ 64 ≤ (lsA[0]'hposA).toNat + v.toNat + false.toNat)
              refine wp_while_record (ts := [.bool, i64])
                (α := Bool × BitVec 64 × List (BitVec 64))
                (fun st => (st.1, st.2.1, ()))
                (fun st => lsA.length - st.2.1.toNat)
                (fun st => 1 ≤ st.2.1.toNat ∧ st.2.1.toNat ≤ lsA.length ∧
                  st.2.2.length = lsA.length + 1 ∧
                  limbsVal (st.2.2.take st.2.1.toNat) +
                    (if st.1 then 1 else 0) * 2 ^ (64 * st.2.1.toNat) =
                    limbsVal (lsA.take st.2.1.toNat) + v.toNat)
                (fun st => array64 lp st.2.2) Frame
                (fun _L hL => by
                  refine hL (c0, 1#64, pk0) m2
                    ⟨Nat.le_refl 1, hposA, by rw [hpk0Len, hdstLen], ?_⟩
                    (by rw [hFrameEq]; fperm hm2)
                  rw [hpk0]
                  change limbsVal ((dstXs.set 0 s0).take 1) + (if c0 then 1 else 0) * 2 ^ (64 * 1) =
                    limbsVal (lsA.take 1) + v.toNat
                  rw [limbsVal_take_set_succ_ma dstXs s0 (by omega), limbsVal_take_succ_ma hposA,
                    limbsVal_take_zero_ma]
                  have hstep := addc_limbs_step_ma (outP := 0) (aP := 0) (bP := 0)
                    (carry := false) (i := 0) (by simp) (addc_toNat_ma (lsA[0]'hposA) v false)
                  simpa [s0, c0] using hstep)
                fun _L ⟨c, i, curXs⟩ mL ⟨hiGe1, hiLe, hcurLen, hsumInv⟩ hmL ih => ?_
              clear hm1a hm2
              dsimp only [Blocks.get] at hiGe1 hiLe hcurLen hsumInv hmL ⊢
              have hfitA : (lsA.length + 1) * 8 < 2 ^ 64 := by
                unfold lkMaxMpzLimbs at hlenMaxA; omega
              by_cases hilt : i.toNat < lsA.length
              · have hult : i.ult (msA.setWidth 64) = true := by
                  unfold BitVec.ult; rw [hna64]; simp [hilt]
                have hi8 : (i * 8#64).toNat / 8 = i.toNat := by
                  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                have hiLtCur : (i * 8#64).toNat / 8 < curXs.length := by omega
                have hiLtA : (i * 8#64).toNat / 8 < lsA.length := by omega
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hFrameEq] at hmL
                sym =>
                  fsteps
                  ftactic =>
                    rename_i mL' pki hpki hpkiLen hmL'
                    let va := lsA[i.toNat]'hilt
                    let si := va + 0#64 + BitVec.ofNat 64 c.toNat
                    let ci := decide (2 ^ 64 ≤ va.toNat + (0#64 : BitVec 64).toNat + c.toNat)
                    refine ih (ci, i + 1#64, pki) mL' (by dsimp only; rw [hi1]; omega)
                      ⟨by dsimp only; rw [hi1]; omega, by dsimp only; rw [hi1]; omega,
                       by dsimp only; rw [hpkiLen, hcurLen], ?_⟩
                      (by rw [hFrameEq]; fperm hmL')
                    dsimp only; rw [hpki, hi1]
                    change limbsVal ((curXs.set i.toNat si).take (i.toNat + 1)) +
                        (if ci then 1 else 0) * 2 ^ (64 * (i.toNat + 1)) =
                      limbsVal (lsA.take (i.toNat + 1)) + v.toNat
                    rw [limbsVal_take_set_succ_ma curXs si (by omega), limbsVal_take_succ_ma hilt]
                    simpa [si, ci] using addc_limbs_step_ma hsumInv (addc_toNat_ma va 0#64 c)
              · have hult : i.ult (msA.setWidth 64) = false := by
                  unfold BitVec.ult; rw [hna64]; simp [hilt]
                have hiEq : i.toNat = lsA.length := by omega
                have hna8 : (msA.setWidth 64 * 8#64).toNat / 8 = lsA.length := by
                  rw [BitVec.toNat_mul, hna64, show (8#64 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                have hnaLtCur : (msA.setWidth 64 * 8#64).toNat / 8 < curXs.length := by omega
                rw [hFrameEq] at hmL
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i mE pkEnd hpkEnd hpkEndLen hmE
                    refine wp_call_spec_ma hFinish ?_; dsimp only [vals, Arg.val]
                    have hlenEnd : pkEnd.length = lsA.length + 1 := hpkEndLen.trans hcurLen
                    have hvalFinal : limbsVal pkEnd = aVal + v.toNat := by
                      rw [hpkEnd]
                      change limbsVal (curXs.set msA.toNat (BitVec.ofNat 64 c.toNat)) = _
                      rw [hszA]
                      exact limbsVal_set_top_ma hcurLen
                        (by simpa only [hiEq, List.take_length, hvalA] using hsumInv)
                    refine ⟨regs, regs1, live, rm, pkEnd, lcap, aVal + v.toNat,
                      lkNatViewMem a (some (msA, mdA, lsA)) ⋆ R, hgeom1, hlpNe, hlpMod, hlpNone,
                      by change (msA.setWidth 64 + 1#64).toNat = pkEnd.length
                         rw [hna1ToNat, hlenEnd],
                      by rw [hlenEnd]; exact hlenMaxA,
                      by rw [hlenEnd]; exact hlcapGe, hlcapLe, hvalFinal,
                      by rw [hRestEq] at hmE; rw [hlenEnd]; dsimp only [lkNatViewMem]; fperm hmE,
                      fun p m' hout => by dsimp only [wp]; exact hQ p m' hout⟩

end

private theorem lk_mpz_add_mpz_view_disj_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
    (msA msB : BitVec 32) (mdA mdB : BitVec 64) (lsA lsB : List (BitVec 64)) (R : Mem 64 → Prop)
    (hwfA : lkNatViewBoundWf a aVal (some (msA, mdA, lsA)))
    (hwfB : lkNatViewBoundWf b bVal (some (msB, mdB, lsB)))
    (hleLimbs : limbLenNat bVal ≤ limbLenNat aVal)
    (hDisj : ((lkNatViewMem a (some (msA, mdA, lsA)) ⋆ lkNatViewMem b (some (msB, mdB, lsB))) ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
    (hQ : ∀ p m',
      LkNatOut rt regs live rm (aVal + bVal) p
        (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ R) m' →
      Q (p, ()) m') :
    Func.wp Γ lk_mpz_add_mpz.body (rt, a, b, ()) m Q X := by
  obtain ⟨⟨hgtA, _, _, hszA, hposA, htopA, hvalA⟩, hlenMaxA⟩ := hwfA
  obtain ⟨⟨hgtB, _, _, hszB, hposB, htopB, hvalB⟩, _⟩ := hwfB
  dsimp only [Func.wp, lk_mpz_add_mpz, lk_mpz_add_mpz_body]
  dsimp only [lkNatViewMem] at hDisj
  have hnotSmallSum : ¬ aVal + bVal ≤ lkMaxSmallNat := by omega
  have hlenLe : lsB.length ≤ lsA.length := by
    have h1 := limbLenNat_eq_of_nonzero_last hposA htopA
    have h2 := limbLenNat_eq_of_nonzero_last hposB htopB
    rw [hvalA] at h1; rw [hvalB] at h2; omega
  have hna64 : (msA.setWidth 64).toNat = lsA.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
  have hnb64 : (msB.setWidth 64).toNat = lsB.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msB.isLt; omega), hszB]
  have hnbNe0 : msB.setWidth 64 ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hnb64] at this; change lsB.length = 0 at this; omega
  have hna1ToNat : (msA.setWidth 64 + 1#64).toNat = lsA.length + 1 := by
    rw [BitVec.toNat_add, hna64, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have hshl3 : ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat = (lsA.length + 1) * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hna1ToNat,
      show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have closeDisj : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
      (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆
       cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆ G) m' →
      (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ G) m' :=
    fun {G m'} hm' =>
      sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)) ⋆ lkNatViewMem b (some (msB, mdB, lsB)))
        (fun _ h => Or.inr h) (by dsimp only [lkNatViewMem]; fperm hm')
  sym =>
    fsteps_nogrp
    · ftactic =>
        exfalso; have : (0x0FFFFFFF : Nat) ≤ (msA.setWidth 64).toNat := by c0_grind
        rw [hna64] at this; unfold lkMaxMpzLimbs at hlenMaxA; omega
    · ftactic =>
        refine wp_call_spec_ma hMalloc ?_; dsimp only [vals, Arg.val]
        refine ⟨regs, live,
          lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
          array64 mdA lsA ⋆ cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆
          array64 mdB lsB ⋆ R, by fperm hDisj, ?_⟩
        rintro lp m1 (⟨rfl, _, hm1⟩ |
          ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
        · sym => fsteps; ftactic =>
            unfold LkNatOut; simp only [hnotSmallSum, ↓reduceIte]
            have hm1' := closeDisj (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
              (by fperm hm1)
            exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm1'⟩
        · change ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
          rw [hshl3] at hlcapGe
          have hlcapLe : lcap ≤ 2 ^ 64 := by omega
          obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
              (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
               cell (t := i32) (a + 12#64) msA ⋆ cell (t := i32) (b + 12#64) msB ⋆ R) := ⟨_, rfl⟩
          have hm1r : (region lp lcap ⋆ (cell64 (a + 16#64) mdA ⋆ cell64 (b + 16#64) mdB ⋆
              array64 mdA lsA ⋆ array64 mdB lsB ⋆ Rest)) m1 := by
            rw [hRestEq]; fperm hm1
          clear hm1 hDisj
          obtain ⟨dstXs, hdstLen, hm1a⟩ :=
            region_split_array64 (p := lp) (n := lsA.length + 1) (cap := lcap)
              (R := cell64 (a + 16#64) mdA ⋆ cell64 (b + 16#64) mdB ⋆
                array64 mdA lsA ⋆ array64 mdB lsB ⋆ Rest) hlcapGe hlcapLe hm1r
          clear hm1r
          obtain ⟨Frame, hFrameEq⟩ : ∃ Frame : Mem 64 → Prop, Frame =
              (array64 mdA lsA ⋆ array64 mdB lsB ⋆
               (region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                  (lcap - (lsA.length + 1) * 8) ⋆
                cell64 (a + 16#64) mdA ⋆ cell64 (b + 16#64) mdB ⋆ Rest)) := ⟨_, rfl⟩
          have hfitA : (lsA.length + 1) * 8 < 2 ^ 64 := by
            unfold lkMaxMpzLimbs at hlenMaxA; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              change wp _ _ _ (.group _ _) _
              refine wp_while_record (ts := [.bool, i64])
                (α := Bool × BitVec 64 × List (BitVec 64))
                (fun st => (st.1, st.2.1, ()))
                (fun st => lsB.length - st.2.1.toNat)
                (fun st => st.2.1.toNat ≤ lsB.length ∧ st.2.2.length = lsA.length + 1 ∧
                  limbsVal (st.2.2.take st.2.1.toNat) +
                    (if st.1 then 1 else 0) * 2 ^ (64 * st.2.1.toNat) =
                    limbsVal (lsA.take st.2.1.toNat) + limbsVal (lsB.take st.2.1.toNat))
                (fun st => array64 lp st.2.2) Frame
                (fun _L hL => hL (false, 0#64, dstXs) m1 ⟨Nat.zero_le _, hdstLen, by simp⟩
                  (by rw [hFrameEq]; fperm hm1a))
                fun _L ⟨c, i, curXs⟩ mL ⟨hiLe, hcurLen, hsumInv⟩ hmL ih => ?_
              clear hm1a
              dsimp only [Blocks.get] at hiLe hcurLen hsumInv hmL ⊢
              by_cases hilt : i.toNat < lsB.length
              · have hult : i.ult (msB.setWidth 64) = true := by
                  unfold BitVec.ult; rw [hnb64]; simp [hilt]
                have hi8 : (i * 8#64).toNat / 8 = i.toNat := by
                  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                have hiLtCur : (i * 8#64).toNat / 8 < curXs.length := by omega
                have hiLtA : (i * 8#64).toNat / 8 < lsA.length := by omega
                have hiLtB : (i * 8#64).toNat / 8 < lsB.length := by omega
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hFrameEq] at hmL
                sym =>
                  fsteps
                  ftactic =>
                    rename_i mL' pki hpki hpkiLen hmL'
                    let va := lsA[i.toNat]'(by omega)
                    let vb := lsB[i.toNat]'hilt
                    let si := va + vb + BitVec.ofNat 64 c.toNat
                    let ci := decide (2 ^ 64 ≤ va.toNat + vb.toNat + c.toNat)
                    refine ih (ci, i + 1#64, pki) mL' (by dsimp only; rw [hi1]; omega)
                      ⟨by dsimp only; rw [hi1]; omega, by dsimp only; rw [hpkiLen, hcurLen], ?_⟩
                      (by rw [hFrameEq]; fperm hmL')
                    dsimp only; rw [hpki, hi1]
                    change limbsVal ((curXs.set i.toNat si).take (i.toNat + 1)) +
                        (if ci then 1 else 0) * 2 ^ (64 * (i.toNat + 1)) =
                      limbsVal (lsA.take (i.toNat + 1)) + limbsVal (lsB.take (i.toNat + 1))
                    rw [limbsVal_take_set_succ_ma curXs si (by omega),
                      limbsVal_take_succ_ma (by omega : i.toNat < lsA.length),
                      limbsVal_take_succ_ma hilt]
                    simpa [si, ci] using addc_limbs_step_ma hsumInv (addc_toNat_ma va vb c)
              · have hult : i.ult (msB.setWidth 64) = false := by
                  unfold BitVec.ult; rw [hnb64]; simp [hilt]
                have hiEqB : i.toNat = lsB.length := Nat.le_antisymm hiLe (Nat.le_of_not_lt hilt)
                rw [hiEqB, List.take_length, hvalB] at hsumInv
                clear ih
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    change wp _ _ _ (.group _ _) _
                    refine wp_while_record (ts := [.bool, i64])
                      (α := Bool × BitVec 64 × List (BitVec 64))
                      (fun st => (st.1, st.2.1, ()))
                      (fun st => lsA.length - st.2.1.toNat)
                      (fun st => st.2.1.toNat ≤ lsA.length ∧ st.2.2.length = lsA.length + 1 ∧
                        limbsVal (st.2.2.take st.2.1.toNat) +
                          (if st.1 then 1 else 0) * 2 ^ (64 * st.2.1.toNat) =
                          limbsVal (lsA.take st.2.1.toNat) + bVal)
                      (fun st => array64 lp st.2.2) Frame
                      (fun _L2 hL2 => hL2 (c, i, curXs) mL
                        ⟨hiEqB ▸ hlenLe, hcurLen, by rwa [hiEqB]⟩ hmL)
                      fun _L2 ⟨c2, i2, curXs2⟩ mL2 ⟨hi2Le, hcur2Len, hsum2Inv⟩ hmL2 ih2 => ?_
                    clear hmL hsumInv
                    dsimp only [Blocks.get] at hi2Le hcur2Len hsum2Inv hmL2 ⊢
                    by_cases hi2lt : i2.toNat < lsA.length
                    · have hult2 : i2.ult (msA.setWidth 64) = true := by
                        unfold BitVec.ult; rw [hna64]; simp [hi2lt]
                      have hi2Lt8 : i2.toNat * 8 < 2 ^ 64 :=
                        Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_lt hi2lt)
                          (by decide)) hfitA
                      have hi2_8 : (i2 * 8#64).toNat / 8 = i2.toNat := by
                        rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                          Nat.mod_eq_of_lt hi2Lt8, Nat.mul_div_left _ (by decide)]
                      have hi2LtCur : (i2 * 8#64).toNat / 8 < curXs2.length := by
                        rw [hi2_8, hcur2Len]; exact Nat.lt_succ_of_lt hi2lt
                      have hi2LtA : (i2 * 8#64).toNat / 8 < lsA.length := by
                        rw [hi2_8]; exact hi2lt
                      have hi2_1 : (i2 + 1#64).toNat = i2.toNat + 1 := by
                        have hlt1 : i2.toNat + 1 < 2 ^ 64 :=
                          Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi2lt)
                            (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _)
                              (Nat.le_mul_of_pos_right _ (by decide))) hfitA)
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt hlt1]
                      rw [hFrameEq] at hmL2
                      sym =>
                        fsteps
                        ftactic =>
                          rename_i mL2' pki2 hpki2 hpki2Len hmL2'
                          let va2 := lsA[i2.toNat]'hi2lt
                          let si2 := va2 + 0#64 + BitVec.ofNat 64 c2.toNat
                          let ci2 := decide (2 ^ 64 ≤ va2.toNat + (0#64 : BitVec 64).toNat +
                            c2.toNat)
                          refine ih2 (ci2, i2 + 1#64, pki2) mL2'
                            (by dsimp only; rw [hi2_1]
                                exact Nat.sub_lt_sub_left hi2lt (Nat.lt_succ_self _))
                            ⟨by dsimp only; rw [hi2_1]; exact Nat.succ_le_of_lt hi2lt,
                             by dsimp only; rw [hpki2Len, hcur2Len], ?_⟩
                            (by rw [hFrameEq]; fperm hmL2')
                          dsimp only; rw [hpki2, hi2_1]
                          change limbsVal ((curXs2.set i2.toNat si2).take (i2.toNat + 1)) +
                              (if ci2 then 1 else 0) * 2 ^ (64 * (i2.toNat + 1)) =
                            limbsVal (lsA.take (i2.toNat + 1)) + bVal
                          rw [limbsVal_take_set_succ_ma curXs2 si2
                              (by rw [hcur2Len]; exact Nat.lt_succ_of_lt hi2lt),
                            limbsVal_take_succ_ma hi2lt]
                          simpa [si2, ci2] using
                            addc_limbs_step_ma hsum2Inv (addc_toNat_ma va2 0#64 c2)
                    · have hult2 : i2.ult (msA.setWidth 64) = false := by
                        unfold BitVec.ult; rw [hna64]; simp [hi2lt]
                      have hi2EqA : i2.toNat = lsA.length :=
                        Nat.le_antisymm hi2Le (Nat.le_of_not_lt hi2lt)
                      have hnaLt8 : lsA.length * 8 < 2 ^ 64 :=
                        Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
                          (by decide)) hfitA
                      have hna8 : (msA.setWidth 64 * 8#64).toNat / 8 = lsA.length := by
                        rw [BitVec.toNat_mul, hna64, show (8#64 : BitVec 64).toNat = 8 from rfl,
                          Nat.mod_eq_of_lt hnaLt8, Nat.mul_div_left _ (by decide)]
                      have hnaLtCur2 : (msA.setWidth 64 * 8#64).toNat / 8 < curXs2.length := by
                        rw [hna8, hcur2Len]; exact Nat.lt_succ_self _
                      clear ih2
                      rw [hFrameEq] at hmL2
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i mE pkEnd hpkEnd hpkEndLen hmE
                          clear hmL2
                          refine wp_call_spec_ma hFinish ?_; dsimp only [vals, Arg.val]
                          have hlenEnd : pkEnd.length = lsA.length + 1 :=
                            hpkEndLen.trans hcur2Len
                          have hvalFinal : limbsVal pkEnd = aVal + bVal := by
                            rw [hpkEnd]
                            change limbsVal (curXs2.set msA.toNat (BitVec.ofNat 64 c2.toNat)) = _
                            rw [hszA]
                            exact limbsVal_set_top_ma hcur2Len
                              (by simpa only [hi2EqA, List.take_length, hvalA] using hsum2Inv)
                          have hmEP : (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                              lkRtMetaMem rt rm ⋆ array64 lp pkEnd ⋆
                              region (lp + BitVec.ofNat 64 (pkEnd.length * 8))
                                (lcap - pkEnd.length * 8) ⋆
                              (lkNatPairViewMem a b (some (msA, mdA, lsA))
                                (some (msB, mdB, lsB)) ⋆ R)) mE := by
                            rw [hRestEq] at hmE
                            have h1 := closeDisj (m' := mE)
                              (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                                lkRtMetaMem rt rm ⋆ array64 lp pkEnd ⋆
                                region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                                  (lcap - (lsA.length + 1) * 8) ⋆ R) (by fperm hmE)
                            rw [hlenEnd]; fperm h1
                          refine ⟨regs, regs1, live, rm, pkEnd, lcap, aVal + bVal,
                            lkNatPairViewMem a b (some (msA, mdA, lsA))
                              (some (msB, mdB, lsB)) ⋆ R,
                            hgeom1, hlpNe, hlpMod, hlpNone,
                            by change (msA.setWidth 64 + 1#64).toNat = pkEnd.length
                               rw [hna1ToNat, hlenEnd],
                            by rw [hlenEnd]; exact hlenMaxA,
                            by rw [hlenEnd]; exact hlcapGe, hlcapLe, hvalFinal, hmEP,
                            fun p m' hout => by dsimp only [wp]; exact hQ p m' hout⟩

public section

theorem lk_mpz_add_mpz_view_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkMpzAddMpzViewSpec xs m Q X → Func.wp Γ lk_mpz_add_mpz.body xs m Q X := by
  rintro ⟨rt, a, b, ⟨⟩⟩ m Q X
    ⟨regs, live, rm, aVal, bVal, msA, msB, mdA, mdB, lsA, lsB, R, hwfA, hwfB, hleLimbs, hm, hQ⟩
  rcases sep_or_l_ma (by fperm hm :
    (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m) with hAlias | hDisj
  · rw [sep_pure_l, sep_pure_l] at hAlias
    obtain ⟨hab, hveq, hmA⟩ := hAlias
    subst hab
    injection hveq with hpEq; injection hpEq with hmsEq hrestEq
    injection hrestEq with hmdEq hlsEq
    subst hmsEq; subst hmdEq; subst hlsEq
    obtain ⟨⟨hgtA, _, _, hszA, hposA, _, hvalA⟩, hlenMaxA⟩ := hwfA
    have hEqVal : aVal = bVal := hvalA.symm.trans hwfB.1.2.2.2.2.2.2
    subst hEqVal
    dsimp only [Func.wp, lk_mpz_add_mpz, lk_mpz_add_mpz_body]
    dsimp only [lkNatViewMem] at hmA
    have hnotSmallSum : ¬ aVal + aVal ≤ lkMaxSmallNat := by omega
    have hna64 : (msA.setWidth 64).toNat = lsA.length := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
    have hnaNe0 : msA.setWidth 64 ≠ 0#64 := fun hz => by
      have := congrArg BitVec.toNat hz; rw [hna64] at this; change lsA.length = 0 at this; omega
    have hna1ToNat : (msA.setWidth 64 + 1#64).toNat = lsA.length + 1 := by
      rw [BitVec.toNat_add, hna64, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
    have hshl3 : ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat = (lsA.length + 1) * 8 := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hna1ToNat,
        show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
        show (2 : Nat) ^ 3 = 8 from rfl,
        Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
    have closeAlias : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
        (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ G) m' →
        (lkNatPairViewMem a a (some (msA, mdA, lsA)) (some (msA, mdA, lsA)) ⋆ G) m' :=
      fun {G m'} hm' =>
        sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA))) (fun _ h => Or.inl ⟨rfl, rfl, h⟩)
          (by dsimp only [lkNatViewMem]; fperm hm')
    sym =>
      fsteps_nogrp
      · ftactic =>
          exfalso; have : (0x0FFFFFFF : Nat) ≤ (msA.setWidth 64).toNat := by c0_grind
          rw [hna64] at this; unfold lkMaxMpzLimbs at hlenMaxA; omega
      · ftactic =>
          refine wp_call_spec_ma hMalloc ?_; dsimp only [vals, Arg.val]
          refine ⟨regs, live,
            lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
            array64 mdA lsA ⋆ R, by fperm hmA, ?_⟩
          rintro lp m1 (⟨rfl, _, hm1⟩ |
            ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
          · sym => fsteps; ftactic =>
              unfold LkNatOut; simp only [hnotSmallSum, ↓reduceIte]
              have hm1' := closeAlias (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                (by fperm hm1)
              exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm1'⟩
          · change ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
            rw [hshl3] at hlcapGe
            have hlcapLe : lcap ≤ 2 ^ 64 := by omega
            obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
                (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                 cell (t := i32) (a + 12#64) msA ⋆ R) := ⟨_, rfl⟩
            have hm1r : (region lp lcap ⋆ (cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest)) m1 :=
              by rw [hRestEq]; fperm hm1
            clear hm1 hmA
            obtain ⟨dstXs, hdstLen, hm1a⟩ :=
              region_split_array64 (p := lp) (n := lsA.length + 1) (cap := lcap)
                (R := cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest) hlcapGe hlcapLe hm1r
            clear hm1r
            obtain ⟨Frame, hFrameEq⟩ : ∃ Frame : Mem 64 → Prop, Frame =
                (array64 mdA lsA ⋆
                 (region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                    (lcap - (lsA.length + 1) * 8) ⋆
                  cell64 (a + 16#64) mdA ⋆ Rest)) := ⟨_, rfl⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                change wp _ _ _ (.group _ _) _
                refine wp_while_record (ts := [.bool, i64])
                  (α := Bool × BitVec 64 × List (BitVec 64))
                  (fun st => (st.1, st.2.1, ()))
                  (fun st => lsA.length - st.2.1.toNat)
                  (fun st => st.2.1.toNat ≤ lsA.length ∧ st.2.2.length = lsA.length + 1 ∧
                    limbsVal (st.2.2.take st.2.1.toNat) +
                      (if st.1 then 1 else 0) * 2 ^ (64 * st.2.1.toNat) =
                      limbsVal (lsA.take st.2.1.toNat) + limbsVal (lsA.take st.2.1.toNat))
                  (fun st => array64 lp st.2.2) Frame
                  (fun _L hL => hL (false, 0#64, dstXs) m1 ⟨Nat.zero_le _, hdstLen, by simp⟩
                    (by rw [hFrameEq]; fperm hm1a))
                  fun _L ⟨c, i, curXs⟩ mL ⟨hiLe, hcurLen, hsumInv⟩ hmL ih => ?_
                clear hm1a
                dsimp only [Blocks.get] at hiLe hcurLen hsumInv hmL ⊢
                have hfitA : (lsA.length + 1) * 8 < 2 ^ 64 := by
                  unfold lkMaxMpzLimbs at hlenMaxA; omega
                by_cases hilt : i.toNat < lsA.length
                · have hult : i.ult (msA.setWidth 64) = true := by
                    unfold BitVec.ult; rw [hna64]; simp [hilt]
                  have hi8 : (i * 8#64).toNat / 8 = i.toNat := by
                    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                      Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                  have hiLtCur : (i * 8#64).toNat / 8 < curXs.length := by omega
                  have hiLtA : (i * 8#64).toNat / 8 < lsA.length := by omega
                  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  rw [hFrameEq] at hmL
                  sym =>
                    fsteps
                    ftactic =>
                      rename_i mL' pki hpki hpkiLen hmL'
                      let va := lsA[i.toNat]'hilt
                      let si := va + va + BitVec.ofNat 64 c.toNat
                      let ci := decide (2 ^ 64 ≤ va.toNat + va.toNat + c.toNat)
                      refine ih (ci, i + 1#64, pki) mL' (by dsimp only; rw [hi1]; omega)
                        ⟨by dsimp only; rw [hi1]; omega, by dsimp only; rw [hpkiLen, hcurLen], ?_⟩
                        (by rw [hFrameEq]; fperm hmL')
                      dsimp only; rw [hpki, hi1]
                      change limbsVal ((curXs.set i.toNat si).take (i.toNat + 1)) +
                          (if ci then 1 else 0) * 2 ^ (64 * (i.toNat + 1)) =
                        limbsVal (lsA.take (i.toNat + 1)) + limbsVal (lsA.take (i.toNat + 1))
                      rw [limbsVal_take_set_succ_ma curXs si (by omega), limbsVal_take_succ_ma hilt]
                      simpa [si, ci] using addc_limbs_step_ma hsumInv (addc_toNat_ma va va c)
                · have hult : i.ult (msA.setWidth 64) = false := by
                    unfold BitVec.ult; rw [hna64]; simp [hilt]
                  have hiEq : i.toNat = lsA.length := by omega
                  have hna8 : (msA.setWidth 64 * 8#64).toNat / 8 = lsA.length := by
                    rw [BitVec.toNat_mul, hna64, show (8#64 : BitVec 64).toNat = 8 from rfl,
                      Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                  have hnaLtCur : (msA.setWidth 64 * 8#64).toNat / 8 < curXs.length := by omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      change wp _ _ _ (.group _ _) _
                      refine wp_while_record (ts := [.bool, i64]) (α := Unit)
                        (fun _ => (c, i, ())) (fun _ => 0) (fun _ => True)
                        (fun _ => array64 lp curXs) Frame
                        (fun _L2 hL2 => hL2 () mL trivial hmL)
                        fun _L2 _ mL2 _ hmL2 _ => ?_
                      dsimp only [Blocks.get] at hmL2 ⊢
                      rw [hFrameEq] at hmL2
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i mE pkEnd hpkEnd hpkEndLen hmE
                          refine wp_call_spec_ma hFinish ?_; dsimp only [vals, Arg.val]
                          have hlenEnd : pkEnd.length = lsA.length + 1 := hpkEndLen.trans hcurLen
                          have hvalFinal : limbsVal pkEnd = aVal + aVal := by
                            rw [hpkEnd]
                            change limbsVal (curXs.set msA.toNat (BitVec.ofNat 64 c.toNat)) = _
                            rw [hszA]
                            exact limbsVal_set_top_ma hcurLen
                              (by simpa only [hiEq, List.take_length, hvalA] using hsumInv)
                          have hmEA : (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                              lkRtMetaMem rt rm ⋆ array64 lp pkEnd ⋆
                              region (lp + BitVec.ofNat 64 (pkEnd.length * 8))
                                (lcap - pkEnd.length * 8) ⋆
                              (lkNatPairViewMem a a (some (msA, mdA, lsA))
                                (some (msA, mdA, lsA)) ⋆ R)) mE := by
                            rw [hRestEq] at hmE
                            have h1 := closeAlias (m' := mE)
                              (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                                lkRtMetaMem rt rm ⋆ array64 lp pkEnd ⋆
                                region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                                  (lcap - (lsA.length + 1) * 8) ⋆ R) (by fperm hmE)
                            rw [hlenEnd]; fperm h1
                          refine ⟨regs, regs1, live, rm, pkEnd, lcap, aVal + aVal,
                            lkNatPairViewMem a a (some (msA, mdA, lsA))
                              (some (msA, mdA, lsA)) ⋆ R,
                            hgeom1, hlpNe, hlpMod, hlpNone,
                            by change (msA.setWidth 64 + 1#64).toNat = pkEnd.length
                               rw [hna1ToNat, hlenEnd],
                            by rw [hlenEnd]; exact hlenMaxA,
                            by rw [hlenEnd]; exact hlcapGe, hlcapLe, hvalFinal, hmEA,
                            fun p m' hout => by dsimp only [wp]; exact hQ p m' hout⟩
  · exact lk_mpz_add_mpz_view_disj_wp Γ hMalloc hFinish rt a b m Q X regs live rm aVal bVal
      msA msB mdA mdB lsA lsB R hwfA hwfB hleLimbs hDisj hQ

theorem lk_nat_succ_view_wp (Γ : Env)
    (hAllocU64 : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec)
    (hAddU64 : Γ.Has "lk_mpz_add_u64" lkMpzAddU64ViewSpec) :
    ∀ xs m Q X, lkNatSuccViewSpec xs m Q X → Func.wp Γ lk_nat_succ.body xs m Q X := by
  rintro ⟨rt, _pool, a, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, va, R, hwfA, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_succ, lk_nat_succ_body]
  cases va with
  | none =>
    obtain ⟨ha, haSc, haUnbox⟩ := lkNatView_scalar_props_ma hwfA.1
    have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
    have hshA : (a >>> (1 : BitVec 64)).toNat = aVal := bv64_shr1_toNat_ma haUnbox
    sym =>
      fsteps
      · ftactic =>
          have hlt : aVal < lkMaxSmallNat := by
            have : (a >>> (1 : BitVec 64)).toNat < lkMaxSmallNat := by
              unfold lkMaxSmallNat; c0_grind
            omega
          have hadd : (a >>> (1 : BitVec 64)) + 1#64 = BitVec.ofNat 64 (aVal + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, hshA, show (1#64 : BitVec 64).toNat = 1 from rfl,
              BitVec.toNat_ofNat]
          unfold LkNatOut; simp only [show aVal + 1 ≤ lkMaxSmallNat by omega, ↓reduceIte]
          exact ⟨by change (((a >>> (1 : BitVec 64)) + 1#64) <<< (1 : BitVec 64)) ||| 1#64 = _
                    rw [hadd]; exact lkBox_eq_shl1_ma _,
            regs, sameRegionsGeom_refl regs, by fperm hm⟩
      · ftactic =>
          have heqMax : aVal = lkMaxSmallNat := by
            have : lkMaxSmallNat ≤ (a >>> (1 : BitVec 64)).toNat := by
              unfold lkMaxSmallNat; c0_grind
            omega
          have hsuccEq : aVal + 1 = 2 ^ 63 := by rw [heqMax]; unfold lkMaxSmallNat; omega
          have hnotSmall : ¬ aVal + 1 ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; omega
          have hnl1 : limbLenNat (aVal + 1) = 1 := by
            rw [hsuccEq]
            exact limbLenNat_singleton_ne_zero_ma (v := 0x8000000000000000#64) (by decide)
          refine wp_call_spec_ma hAllocU64 ?_; dsimp only [vals, Arg.val]
          refine ⟨regs, live, rm, lkNatViewMem a none ⋆ R, by fperm hm, ?_⟩
          rintro p m1 (⟨rfl, regs', hgeom', hm1⟩ |
            ⟨regs', lp, lcap, zcap, hgeom', hpNe, hpSc, hpMod, hlpNe, hlpNeP, hlpMod,
              h8le, h24le, hlpNone, hpNone, hm1⟩)
          · dsimp only [wp]; refine hQ 0#64 m1 ?_
            unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
            exact Or.inl ⟨trivial, regs', hgeom', hm1⟩
          · dsimp only [wp]; refine hQ p m1 ?_
            unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
            exact Or.inr ⟨regs', lp, [0x8000000000000000#64], lcap, zcap,
              hgeom', hpNe, hpSc, hpMod, hlpNe, hlpNeP, hlpMod,
              by simp [hnl1], Nat.zero_lt_succ 0, by decide,
              by rw [limbsVal_singleton_ma, hsuccEq]; rfl,
              by simpa using h8le, h24le, hlpNone, hpNone, by simpa using hm1⟩
  | some t =>
    rcases t with ⟨msA, mdA, lsA⟩
    have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar_ma hwfA.1.2.1
    sym =>
      fsteps
      ftactic =>
        refine wp_call_spec_ma hAddU64 ?_; dsimp only [vals, Arg.val]
        exact ⟨regs, live, rm, aVal, msA, mdA, lsA, R, hwfA, hm,
          fun p m1 hout => by dsimp only [wp]; exact hQ p m1 hout⟩

theorem lk_nat_add_view_wp (Γ : Env)
    (hAllocU64 : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec)
    (hAddU64 : Γ.Has "lk_mpz_add_u64" lkMpzAddU64ViewSpec)
    (hAddMpz : Γ.Has "lk_mpz_add_mpz" lkMpzAddMpzViewSpec) :
    ∀ xs m Q X, lkNatAddViewSpec xs m Q X → Func.wp Γ lk_nat_add.body xs m Q X := by
  rintro ⟨rt, _pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, va, vb, R, hwfA, hwfB, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_add, lk_nat_add_body]
  cases va with
  | none =>
    obtain ⟨ha, haSc, haUnbox⟩ := lkNatView_scalar_props_ma hwfA.1
    have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
    cases vb with
    | none =>
      obtain ⟨hb, hbSc, hbUnbox⟩ := lkNatView_scalar_props_ma hwfB.1
      have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
      have hsumLt64 : aVal + bVal < 2 ^ 64 := by unfold lkMaxSmallNat at ha hb; omega
      let s : BitVec 64 := (a >>> 1) + (b >>> 1)
      have hsToNat : s.toNat = aVal + bVal := by
        change (lkUnbox a + lkUnbox b).toNat = aVal + bVal
        rw [BitVec.toNat_add, haUnbox, hbUnbox, Nat.mod_eq_of_lt hsumLt64]
      have hsBv : s = BitVec.ofNat 64 (aVal + bVal) := by
        apply BitVec.eq_of_toNat_eq; rw [hsToNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumLt64]
      by_cases hsumLe : aVal + bVal ≤ lkMaxSmallNat
      · have hsLeMax : s.toNat ≤ 0x7FFFFFFFFFFFFFFF := by rw [hsToNat]; exact hsumLe
        sym => fsteps; ftactic =>
          unfold LkNatOut; simp only [hsumLe, ↓reduceIte]
          exact ⟨by change (s <<< 1) ||| 1#64 = _; rw [hsBv]; rfl,
            regs, sameRegionsGeom_refl regs, by fperm hm⟩
      · have hsGtMax : 0x7FFFFFFFFFFFFFFF < s.toNat := by
          rw [hsToNat]; unfold lkMaxSmallNat at hsumLe; omega
        have hsNe0 : s ≠ 0#64 := fun hz => by
          have := congrArg BitVec.toNat hz; rw [hsToNat] at this
          change aVal + bVal = 0 at this; unfold lkMaxSmallNat at hsumLe; omega
        have hnl1 : limbLenNat (aVal + bVal) = 1 := by
          rw [← hsToNat]; exact limbLenNat_singleton_ne_zero_ma hsNe0
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_spec_ma hAllocU64 ?_; dsimp only [vals, Arg.val]
          refine ⟨regs, live, rm, lkNatPairViewMem a b none none ⋆ R, by fperm hm, ?_⟩
          rintro p m1 (⟨rfl, regs', hgeom', hm1⟩ |
            ⟨regs', lp, lcap, zcap, hgeom', hpNe, hpSc, hpMod, hlpNe, hlpNeP, hlpMod,
              h8le, h24le, hlpNone, hpNone, hm1⟩)
          · dsimp only [wp, vals, Arg.val]; refine hQ 0#64 m1 ?_
            unfold LkNatOut; simp only [hsumLe, ↓reduceIte]
            exact Or.inl ⟨trivial, regs', hgeom', hm1⟩
          · dsimp only [wp, vals, Arg.val]; refine hQ p m1 ?_
            unfold LkNatOut; simp only [hsumLe, ↓reduceIte]
            exact Or.inr ⟨regs', lp, [s], lcap, zcap,
              hgeom', hpNe, hpSc, hpMod, hlpNe, hlpNeP, hlpMod,
              by simp [hnl1], Nat.zero_lt_succ 0, by simpa using hsNe0,
              by rw [limbsVal_singleton_ma, hsToNat],
              by simpa using h8le, h24le, hlpNone, hpNone, hm1⟩
    | some tB =>
      rcases tB with ⟨msB, mdB, lsB⟩
      have hbEv : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar_ma hwfB.1.2.1
      have hmB : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
          lkNatViewMem b (some (msB, mdB, lsB)) ⋆ R) m := by
        rcases sep_or_l_ma (by fperm hm :
          (lkNatPairViewMem a b none (some (msB, mdB, lsB)) ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m) with hAl | hDj
        · rw [sep_pure_l, sep_pure_l] at hAl; cases hAl.2.1
        · dsimp only [lkNatViewMem] at hDj ⊢; rw [emp_sep] at hDj; fperm hDj
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_spec_ma hAddU64 ?_; dsimp only [vals, Arg.val]
        refine ⟨regs, live, rm, bVal, msB, mdB, lsB, R, hwfB, hmB, fun p m1 hout => ?_⟩
        dsimp only [wp, vals, Arg.val]
        rw [show (a >>> 1).toNat = aVal from haUnbox, Nat.add_comm bVal aVal] at hout
        refine hQ p m1 (lkNatOut_mono_ma (fun m0 hm0 => ?_) hout)
        exact sep_mono (P := lkNatViewMem b (some (msB, mdB, lsB)))
          (P' := lkNatPairViewMem a b none (some (msB, mdB, lsB)))
          (fun _ h => Or.inr (by dsimp only [lkNatViewMem]; rw [emp_sep]; exact h)) hm0
  | some tA =>
    rcases tA with ⟨msA, mdA, lsA⟩
    have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar_ma hwfA.1.2.1
    cases vb with
    | none =>
      obtain ⟨hb, hbSc, hbUnbox⟩ := lkNatView_scalar_props_ma hwfB.1
      have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
      have hmA : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
          lkNatViewMem a (some (msA, mdA, lsA)) ⋆ R) m := by
        rcases sep_or_l_ma (by fperm hm :
          (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m) with hAl | hDj
        · rw [sep_pure_l, sep_pure_l] at hAl; cases hAl.2.1
        · dsimp only [lkNatViewMem] at hDj ⊢; rw [sep_emp] at hDj; fperm hDj
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_spec_ma hAddU64 ?_; dsimp only [vals, Arg.val]
        refine ⟨regs, live, rm, aVal, msA, mdA, lsA, R, hwfA, hmA, fun p m1 hout => ?_⟩
        dsimp only [wp, vals, Arg.val]
        rw [show (b >>> 1).toNat = bVal from hbUnbox] at hout
        refine hQ p m1 (lkNatOut_mono_ma (fun m0 hm0 => ?_) hout)
        exact sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)))
          (P' := lkNatPairViewMem a b (some (msA, mdA, lsA)) none)
          (fun _ h => Or.inr (by dsimp only [lkNatViewMem]; rw [sep_emp]; exact h)) hm0
    | some tB =>
      rcases tB with ⟨msB, mdB, lsB⟩
      have hbEv : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar_ma hwfB.1.2.1
      have hlenA : lsA.length = limbLenNat aVal := by
        rw [← hwfA.1.2.2.2.2.2.2]
        exact limbLenNat_eq_of_nonzero_last hwfA.1.2.2.2.2.1 hwfA.1.2.2.2.2.2.1
      have hlenB : lsB.length = limbLenNat bVal := by
        rw [← hwfB.1.2.2.2.2.2.2]
        exact limbLenNat_eq_of_nonzero_last hwfB.1.2.2.2.2.1 hwfB.1.2.2.2.2.2.1
      have hszA := hwfA.1.2.2.2.1
      have hszB := hwfB.1.2.2.2.1
      have hmCellA : ∃ Ra, (cell (t := i32) (a + 12#64) msA ⋆ Ra) m := by
        rcases sep_or_l_ma (by fperm hm :
          (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m) with hAl | hDj
        · rw [sep_pure_l, sep_pure_l] at hAl; obtain ⟨_, _, hmA⟩ := hAl
          dsimp only [lkNatViewMem] at hmA; exact ⟨_, by fperm hmA⟩
        · dsimp only [lkNatViewMem] at hDj; exact ⟨_, by fperm hDj⟩
      have hmCellB : ∃ Rb, (cell (t := i32) (b + 12#64) msB ⋆ Rb) m := by
        rcases sep_or_l_ma (by fperm hm :
          (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m) with hAl | hDj
        · rw [sep_pure_l, sep_pure_l] at hAl
          obtain ⟨rfl, hveq, hmA⟩ := hAl
          injection hveq with hpEq; injection hpEq with hmsEq _; subst hmsEq
          dsimp only [lkNatViewMem] at hmA; exact ⟨_, by fperm hmA⟩
        · dsimp only [lkNatViewMem] at hDj; exact ⟨_, by fperm hDj⟩
      obtain ⟨Ra, hRa⟩ := hmCellA; obtain ⟨Rb, hRb⟩ := hmCellB
      by_cases hltN : msA.toNat < msB.toNat
      · have hleBA : limbLenNat aVal ≤ limbLenNat bVal :=
          Nat.le_of_lt (by rwa [← hlenA, ← hlenB, ← hszA, ← hszB])
        have hmSwap : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
            lkNatPairViewMem b a (some (msB, mdB, lsB)) (some (msA, mdA, lsA)) ⋆ R) m := by
          rcases sep_or_l_ma (by fperm hm :
            (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆
              (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m) with hAl | hDj
          · rw [sep_pure_l, sep_pure_l] at hAl
            obtain ⟨rfl, hveq, hmA⟩ := hAl; cases hveq
            have h1 := sep_mono (P' := lkNatPairViewMem a a (some (msA, mdA, lsA))
              (some (msA, mdA, lsA))) (fun _ h => Or.inl ⟨rfl, rfl, h⟩) hmA
            fperm h1
          · have h1 := sep_mono (P := lkNatViewMem b (some (msB, mdB, lsB)) ⋆
                lkNatViewMem a (some (msA, mdA, lsA)))
              (P' := lkNatPairViewMem b a (some (msB, mdB, lsB)) (some (msA, mdA, lsA)))
              (fun _ h => Or.inr h) (by fperm hDj)
            fperm h1
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_spec_ma hAddMpz ?_; dsimp only [vals, Arg.val]
          refine ⟨regs, live, rm, bVal, aVal, msB, msA, mdB, mdA, lsB, lsA, R, hwfB, hwfA, hleBA,
            hmSwap, fun p m1 hout => ?_⟩
          dsimp only [wp, vals, Arg.val]; rw [Nat.add_comm bVal aVal] at hout
          refine hQ p m1 (lkNatOut_mono_ma (fun m0 hm0 => ?_) hout)
          rcases sep_or_l_ma hm0 with hAl | hDj
          · rw [sep_pure_l, sep_pure_l] at hAl; obtain ⟨rfl, hveq, h1⟩ := hAl; cases hveq
            exact sep_mono (fun _ h => Or.inl ⟨rfl, rfl, h⟩) h1
          · exact sep_mono (fun _ h => Or.inr h) (by fperm hDj)
      · have hgeN : msB.toNat ≤ msA.toNat := Nat.le_of_not_lt hltN
        have hleAB : limbLenNat bVal ≤ limbLenNat aVal := by
          rwa [← hlenA, ← hlenB, ← hszA, ← hszB]
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_spec_ma hAddMpz ?_; dsimp only [vals, Arg.val]
          exact ⟨regs, live, rm, aVal, bVal, msA, msB, mdA, mdB, lsA, lsB, R, hwfA, hwfB, hleAB,
            hm, fun p m1 hout => by dsimp only [wp, vals, Arg.val]; exact hQ p m1 hout⟩

theorem lk_nat_sub_view_wp (Γ : Env)
    (hBle : Γ.Has "lk_nat_ble" lkNatBleSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatSubViewSpec xs m Q X → Func.wp Γ lk_nat_sub.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X
    ⟨regs, live, rm, aVal, bVal, va, vb, R, hwfA, hwfB, ⟨Rble, hmBle⟩, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_sub, lk_nat_sub_body]
  refine wp_call_spec_ma hBle ?_; dsimp only [vals, Arg.val]
  refine ⟨aVal, bVal, Rble, hmBle, ?_⟩
  by_cases hle : aVal ≤ bVal
  · simp only [hle, ↓reduceIte]
    have hsub0 : aVal - bVal = 0 := by omega
    sym => fsteps; ftactic =>
      refine Or.inr ?_; unfold LkNatOut
      simp only [hsub0, show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega, ↓reduceIte]
      exact ⟨by decide, regs, sameRegionsGeom_refl regs, by fperm hm⟩
  · simp only [hle, ↓reduceIte]
    have hltBA : bVal < aVal := by omega
    have hDisj : ((lkNatViewMem a va ⋆ lkNatViewMem b vb) ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m := by
      rcases sep_or_l_ma (by fperm hm :
        (lkNatPairViewMem a b va vb ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
        with hAl | hDj
      · rw [sep_pure_l, sep_pure_l] at hAl; obtain ⟨rfl, rfl, _⟩ := hAl
        exfalso
        cases va with
        | none =>
          have h1 := (lkNatView_scalar_props_ma hwfA.1).2.2
          have h2 := (lkNatView_scalar_props_ma hwfB.1).2.2; omega
        | some t =>
          have h1 := hwfA.1.2.2.2.2.2.2; have h2 := hwfB.1.2.2.2.2.2.2; omega
      · exact hDj
    cases va with
    | none =>
      obtain ⟨ha, haSc, haUnbox⟩ := lkNatView_scalar_props_ma hwfA.1
      cases vb with
      | some _ => exfalso; have := hwfB.1.1; omega
      | none =>
        obtain ⟨_, _, hbUnbox⟩ := lkNatView_scalar_props_ma hwfB.1
        have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
        have hshA : (a >>> (1 : BitVec 64)).toNat = aVal := bv64_shr1_toNat_ma haUnbox
        have hshB : (b >>> (1 : BitVec 64)).toNat = bVal := bv64_shr1_toNat_ma hbUnbox
        have hsubBv : (a >>> (1 : BitVec 64)) - (b >>> (1 : BitVec 64)) =
            BitVec.ofNat 64 (aVal - bVal) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hshA, hshB,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at ha; omega)]
        sym => fsteps; ftactic =>
          refine Or.inr ?_; unfold LkNatOut
          simp only [show aVal - bVal ≤ lkMaxSmallNat by omega, ↓reduceIte]
          exact ⟨by change (((a >>> (1 : BitVec 64)) - (b >>> (1 : BitVec 64))) <<<
                      (1 : BitVec 64)) ||| (1 : BitVec 64) = _
                    rw [hsubBv]; exact lkBox_eq_shl1_ma _,
            regs, sameRegionsGeom_refl regs, by fperm hm⟩
    | some tA =>
      rcases tA with ⟨msA, mdA, lsA⟩
      obtain ⟨⟨hgtA, haSc, _, hszA, hposA, _, hvalA⟩, hlenMaxA⟩ := hwfA
      have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar_ma haSc
      have hna64 : (msA.setWidth 64).toNat = lsA.length := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
      have hnaNe0 : msA.setWidth 64 ≠ 0#64 := fun hz => by
        have := congrArg BitVec.toNat hz; rw [hna64] at this; change lsA.length = 0 at this; omega
      have hnaLtMax : (msA.setWidth 64).toNat < 0x0FFFFFFF := by
        rw [hna64]; unfold lkMaxMpzLimbs at hlenMaxA; exact hlenMaxA
      cases vb with
      | none =>
        obtain ⟨_, hbSc, hbUnbox⟩ := lkNatView_scalar_props_ma hwfB.1
        have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
        have hshB : (b >>> (1 : BitVec 64)).toNat = bVal := bv64_shr1_toNat_ma hbUnbox
        have hna1ToNat : (msA.setWidth 64 + 1#64).toNat = lsA.length + 1 := by
          rw [BitVec.toNat_add, hna64, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
        have hshl3 : ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat =
            (lsA.length + 1) * 8 := by
          rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hna1ToNat,
            show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
            show (2 : Nat) ^ 3 = 8 from rfl,
            Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
        have hnaShl3 : msA.setWidth 64 <<< (3 : BitVec 64) = BitVec.ofNat 64 (lsA.length * 8) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hna64, BitVec.toNat_ofNat,
            show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
            Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
        have closeA : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
            (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ G) m' →
            (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ G) m' := fun {G m'} hm' =>
          sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)))
            (P' := lkNatPairViewMem a b (some (msA, mdA, lsA)) none)
            (fun _ h => Or.inr (by dsimp only [lkNatViewMem]; rw [sep_emp]; exact h))
            (by dsimp only [lkNatViewMem]; fperm hm')
        dsimp only [lkNatViewMem] at hDisj; rw [sep_emp] at hDisj
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun p m' => p.1 = msA.setWidth 64 + 1#64 ∧ m' = m)
            (fun _ ⟨words, ⟨⟩⟩ m' ⟨hwEq, hm'Eq⟩ => ?_)
            (fun Jw hJw => by sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
          dsimp only at hwEq; subst hwEq; subst hm'Eq
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec_ma hMalloc ?_; dsimp only [vals, Arg.val]
            refine ⟨regs, live,
              lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
              array64 mdA lsA ⋆ R, by fperm hDisj, ?_⟩
            rintro lp m1 (⟨rfl, _, hm1⟩ |
              ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
            · sym => fsteps; ftactic =>
                have hm1' := closeA (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                  (by fperm hm1)
                exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm1'⟩
            · change ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
              rw [hshl3] at hlcapGe
              have hlcapLe : lcap ≤ 2 ^ 64 := by omega
              let Rsc := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
                array64 mdA lsA ⋆ R
              obtain ⟨dstXs, hdstLen, hm1a⟩ := region_split_array64 (p := lp)
                (n := lsA.length + 1) (cap := lcap) (R := Rsc)
                hlcapGe hlcapLe (by dsimp only [Rsc]; fperm hm1)
              clear hm1 hDisj
              let ub := b >>> (1 : BitVec 64)
              let nbBv : BitVec 64 := if ub = 0#64 then 0#64 else 1#64
              have hnaMul8 : (msA.setWidth 64 * 8#64).toNat / 8 = lsA.length := by
                rw [BitVec.toNat_mul, hna64, show (8#64 : BitVec 64).toNat = 8 from rfl,
                  Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega),
                  Nat.mul_div_left _ (by decide)]
              have hnaLtDst : (msA.setWidth 64 * 8#64).toNat / 8 < dstXs.length := by omega
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_group
                  (fun p m2 => p.1 = lp + BitVec.ofNat 64 (lsA.length * 8) ∧ p.2.1 = nbBv ∧
                    (array64 lp (dstXs.take lsA.length) ⋆
                     array64 (lp + BitVec.ofNat 64 (lsA.length * 8)) [ub] ⋆
                     region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                       (lcap - (lsA.length + 1) * 8) ⋆ Rsc) m2)
                  (fun _ ⟨bPtr, nb', ⟨⟩⟩ m2 ⟨hbPtr, hnb', hm2⟩ => ?_) (fun Jb hJb => ?_)
                · dsimp only at hbPtr hnb'; subst hbPtr; subst hnb'
                  dsimp only [Rsc] at hm2
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_spec_ma hSub ?_; dsimp only [vals, Arg.val]
                    have htakeA : limbsVal (lsA.take (msA.setWidth 64).toNat) = aVal := by
                      rw [hna64, List.take_length, hvalA]
                    have htakeB : limbsVal ([ub].take nbBv.toNat) = bVal := by
                      dsimp only [nbBv]; by_cases hub0 : ub = 0#64
                      · simp only [hub0, ↓reduceIte]
                        have : bVal = 0 := by rw [← hshB]; change ub.toNat = 0; rw [hub0]; rfl
                        simp [this]
                      · simp only [hub0, ↓reduceIte]; change limbsVal ([ub].take 1) = bVal
                        rw [show [ub].take 1 = [ub] from rfl, limbsVal_singleton_ma]; exact hshB
                    refine ⟨lsA, [ub], dstXs.take lsA.length,
                      region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                        (lcap - (lsA.length + 1) * 8) ⋆
                      MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                      lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆
                      cell64 (a + 16#64) mdA ⋆ R,
                      by rw [hna64]; exact Nat.le_refl _,
                      by dsimp only [nbBv]; split <;> simp,
                      by rw [hna64, List.length_take_of_le (by omega)]; exact Nat.le_refl _,
                      by rw [htakeA, htakeB]; omega, by fperm hm2, ?_⟩
                    intro outXs' m3 houtLen htnLeOut hvalOut hm3
                    rw [htakeA, htakeB] at htnLeOut hvalOut ⊢
                    have houtLenEq : outXs'.length = lsA.length := by
                      rw [houtLen, List.length_take_of_le (by omega)]
                    have htnLeA : limbLenNat (aVal - bVal) ≤ lsA.length := by
                      rwa [List.length_take_of_le (by omega)] at htnLeOut
                    have hjoin : (array64 lp (outXs' ++ [ub]) ⋆
                        region (lp + BitVec.ofNat 64 ((outXs' ++ [ub]).length * 8))
                          (lcap - (outXs' ++ [ub]).length * 8) ⋆
                        (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                         lkRtMetaMem rt rm ⋆
                         (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ R))) m3 := by
                      have hm3c := closeA (m' := m3)
                        (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                          lkRtMetaMem rt rm ⋆ array64 lp outXs' ⋆
                          array64 (lp + BitVec.ofNat 64 (lsA.length * 8)) [ub] ⋆
                          region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                            (lcap - (lsA.length + 1) * 8) ⋆ R) (by fperm hm3)
                      rw [array64_append, houtLenEq,
                        show BitVec.ofNat 64 (8 * lsA.length) =
                          BitVec.ofNat 64 (lsA.length * 8) by rw [Nat.mul_comm],
                        List.length_append, List.length_singleton, houtLenEq]
                      fperm hm3c
                    exact lk_shrink_finish_wp_ma (outXs := outXs' ++ [ub])
                      hFinish hgeom1 hlpNe hlpMod hlpNone (by simp [houtLenEq]; omega)
                      (by unfold lkMaxMpzLimbs at hlenMaxA ⊢; omega)
                      (by simp [houtLenEq]; exact hlcapGe) hlcapLe
                      (by rw [List.take_append_of_le_length (by omega)]; exact hvalOut)
                      hjoin (fun p m' hout => by dsimp only [wp]; exact hQ p m' (Or.inr hout))
                · sym => fsteps_nogrp; ftactic =>
                    rename_i m2 pk hpk hpkLen hm2
                    have hpkSplit : pk = dstXs.take lsA.length ++ [ub] := by
                      rw [hpk, hszA]; exact list_set_last_split_ma hdstLen
                    have hm2s : (array64 lp (dstXs.take lsA.length) ⋆
                        array64 (lp + BitVec.ofNat 64 (lsA.length * 8)) [ub] ⋆
                        region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                          (lcap - (lsA.length + 1) * 8) ⋆ Rsc) m2 := by
                      rw [hpkSplit, array64_append, List.length_take_of_le (by omega),
                        show BitVec.ofNat 64 (8 * lsA.length) =
                          BitVec.ofNat 64 (lsA.length * 8) by rw [Nat.mul_comm]] at hm2
                      fperm hm2
                    refine wp_join_group (fun p m' => p.1 = nbBv ∧ m' = m2)
                      (fun _ ⟨nb0, ⟨⟩⟩ m' ⟨hnb0, hm'⟩ => by
                        dsimp only [Blocks.get, wp, vals, Arg.val] at hnb0 ⊢
                        subst hnb0; subst hm'
                        exact hJb (lp + (msA.setWidth 64 <<< (3 : BitVec 64)), nbBv, ()) m2
                          ⟨by rw [hnaShl3], rfl, hm2s⟩) (fun Jn hJn => ?_)
                    by_cases hub0 : ub = 0#64
                    · sym => fsteps; tactic => simp [nbBv, hub0]
                    · sym => fsteps; tactic => simp [nbBv, hub0]
      | some tB =>
        rcases tB with ⟨msB, mdB, lsB⟩
        obtain ⟨⟨_, hbSc, _, hszB, _, _, hvalB⟩, _⟩ := hwfB
        have hbEv : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar_ma hbSc
        have hnb64 : (msB.setWidth 64).toNat = lsB.length := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msB.isLt; omega), hszB]
        have hshl3 : (msA.setWidth 64 <<< (3 : BitVec 64)).toNat = lsA.length * 8 := by
          rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hna64,
            show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
            show (2 : Nat) ^ 3 = 8 from rfl,
            Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
        have closeAB : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
            (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆
             cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆ G) m' →
            (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ G) m' :=
          fun {G m'} hm' =>
            sep_mono
              (P := lkNatViewMem a (some (msA, mdA, lsA)) ⋆ lkNatViewMem b (some (msB, mdB, lsB)))
              (fun _ h => Or.inr h) (by dsimp only [lkNatViewMem]; fperm hm')
        dsimp only [lkNatViewMem] at hDisj
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun p m' => p.1 = msA.setWidth 64 ∧ m' = m)
            (fun _ ⟨words, ⟨⟩⟩ m' ⟨hwEq, hm'Eq⟩ => ?_)
            (fun Jw hJw => by sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
          dsimp only at hwEq; subst hwEq; subst hm'Eq
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec_ma hMalloc ?_; dsimp only [vals, Arg.val]
            refine ⟨regs, live,
              lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
              array64 mdA lsA ⋆ cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆
              array64 mdB lsB ⋆ R, by fperm hDisj, ?_⟩
            rintro lp m1 (⟨rfl, _, hm1⟩ |
              ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
            · sym => fsteps; ftactic =>
                have hm1' := closeAB (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                  (by fperm hm1)
                exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm1'⟩
            · change (msA.setWidth 64 <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
              rw [hshl3] at hlcapGe
              have hlcapLe : lcap ≤ 2 ^ 64 := by omega
              obtain ⟨dstXs, hdstLen, hm1a⟩ := region_split_array64 (p := lp) (n := lsA.length)
                (cap := lcap) (R := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                  lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
                  array64 mdA lsA ⋆ cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆
                  array64 mdB lsB ⋆ R)
                hlcapGe hlcapLe (by fperm hm1)
              clear hm1 hDisj
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_group
                  (fun p m2 => p.1 = mdB ∧ p.2.1 = msB.setWidth 64 ∧ m2 = m1)
                  (fun _ ⟨bPtr, nb', ⟨⟩⟩ m2 ⟨hbPtr, hnb', hm2⟩ => ?_)
                  (fun Jb hJb => by sym => fsteps; tactic => exact ⟨rfl, rfl, rfl⟩)
                dsimp only at hbPtr hnb'; subst bPtr; subst nb'; subst hm2
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_spec_ma hSub ?_; dsimp only [vals, Arg.val]
                  have htakeA : limbsVal (lsA.take (msA.setWidth 64).toNat) = aVal := by
                    rw [hna64, List.take_length, hvalA]
                  have htakeB : limbsVal (lsB.take (msB.setWidth 64).toNat) = bVal := by
                    rw [hnb64, List.take_length, hvalB]
                  refine ⟨lsA, lsB, dstXs,
                    region (lp + BitVec.ofNat 64 (lsA.length * 8)) (lcap - lsA.length * 8) ⋆
                    MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                    lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆
                    cell64 (a + 16#64) mdA ⋆ cell (t := i32) (b + 12#64) msB ⋆
                    cell64 (b + 16#64) mdB ⋆ R,
                    by rw [hna64]; exact Nat.le_refl _,
                    by rw [hnb64]; exact Nat.le_refl _,
                    by rw [hna64, hdstLen]; exact Nat.le_refl _,
                    by rw [htakeA, htakeB]; omega, by fperm hm1a, ?_⟩
                  intro outXs' m3 houtLen htnLeOut hvalOut hm3
                  rw [htakeA, htakeB] at htnLeOut hvalOut ⊢
                  have houtLenEq : outXs'.length = lsA.length := houtLen.trans hdstLen
                  have htnLeA : limbLenNat (aVal - bVal) ≤ lsA.length := by
                    rwa [hdstLen] at htnLeOut
                  have hm3c := closeAB (m' := m3)
                    (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                      lkRtMetaMem rt rm ⋆ array64 lp outXs' ⋆
                      region (lp + BitVec.ofNat 64 (lsA.length * 8)) (lcap - lsA.length * 8) ⋆ R)
                    (by fperm hm3)
                  exact lk_shrink_finish_wp_ma hFinish hgeom1 hlpNe hlpMod hlpNone
                    (by omega) (by unfold lkMaxMpzLimbs at hlenMaxA ⊢; omega)
                    (by rw [houtLenEq]; exact hlcapGe) hlcapLe hvalOut
                    (by rw [houtLenEq]; fperm hm3c)
                    (fun p m' hout => by dsimp only [wp]; exact hQ p m' (Or.inr hout))

/-! ## 4. Direct `LkTwoZoneExtInv` Lifts (`succ`, `add`, `sub`, `mul`) -/

/-- Lift `lkNatSuccViewSpec` directly onto `LkTwoZoneExtInv` + `LkFreshMpzStep`. -/
theorem lkAlg_natSucc_twoZoneExt {rt pool a : BitVec 64} {aVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmpz : LkHeapMpzBoundWf H) (ha : LiveNatIn H a aVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', LkFreshMpzStep H H' p (aVal + 1) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (p, ()) m') :
    lkNatSuccViewSpec (rt, pool, a, ()) m Q X := by
  obtain ⟨regs, live, rm, va, Rm, hwfA, hmU, hPack⟩ :=
    lkTwoZoneExt_liveNatView_unpack hmpz ha hm
  have hLimA := limbLenNat_of_liveNat hmpz ha
  have hLim1 : limbLenNat 1 ≤ 1 := limbLenNat_le_of_lt_pow64 (by decide)
  have hResLe : limbLenNat (aVal + 1) ≤ lkMaxMpzLimbs := by
    have h := limbLenNat_add_le_max_succ (a := aVal) (b := 1)
    unfold lkMaxMpzLimbs at hLimA ⊢; omega
  refine ⟨regs, live, rm, aVal, va, Rm, hwfA, hmU, fun p m' hout => ?_⟩
  obtain ⟨H', hStep, hm'⟩ := hPack (aVal + 1) p m' (fun _ => hResLe) (Or.inr hout)
  exact hQ p H' m' hStep hm'

/-- Lift `lkNatAddViewSpec` directly onto `LkTwoZoneExtInv` + `LkFreshMpzStep`. -/
theorem lkAlg_natAdd_twoZoneExt {rt pool a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmpz : LkHeapMpzBoundWf H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', LkFreshMpzStep H H' p (aVal + bVal) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (p, ()) m') :
    lkNatAddViewSpec (rt, pool, a, b, ()) m Q X := by
  obtain ⟨regs, live, rm, va, vb, Rm, hwfA, hwfB, hmU, hPack⟩ :=
    lkTwoZoneExt_liveNatPairView_unpack hmpz ha hb hm
  have hLimA := limbLenNat_of_liveNat hmpz ha
  have hLimB := limbLenNat_of_liveNat hmpz hb
  have hResLe : limbLenNat (aVal + bVal) ≤ lkMaxMpzLimbs := by
    have h := limbLenNat_add_le_max_succ (a := aVal) (b := bVal)
    unfold lkMaxMpzLimbs at hLimA hLimB ⊢; omega
  refine ⟨regs, live, rm, aVal, bVal, va, vb, Rm, hwfA, hwfB, hmU, fun p m' hout => ?_⟩
  obtain ⟨H', hStep, hm'⟩ := hPack (aVal + bVal) p m' (fun _ => hResLe) (Or.inr hout)
  exact hQ p H' m' hStep hm'

/-- Lift `lkNatSubViewSpec` directly onto `LkTwoZoneExtInv` + `LkFreshMpzStep` (preserving strict
`limbLenNat (aVal - bVal) < lkMaxMpzLimbs` unconditionally!). -/
theorem lkAlg_natSub_twoZoneExt {rt pool a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmpz : LkHeapMpzBoundWf H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', LkFreshMpzStep H H' p (aVal - bVal) →
      limbLenNat (aVal - bVal) < lkMaxMpzLimbs →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (p, ()) m') :
    lkNatSubViewSpec (rt, pool, a, b, ()) m Q X := by
  have hBle := lkTwoZoneExt_liveNatPair_readOnly hmpz ha hb hm
  obtain ⟨regs, live, rm, va, vb, Rm, hwfA, hwfB, hmU, hPack⟩ :=
    lkTwoZoneExt_liveNatPairView_unpack hmpz ha hb hm
  have hLimA := limbLenNat_of_liveNat hmpz ha
  have hResLt : limbLenNat (aVal - bVal) < lkMaxMpzLimbs :=
    Nat.lt_of_le_of_lt (limbLenNat_mono_ma (Nat.sub_le aVal bVal)) hLimA
  refine ⟨regs, live, rm, aVal, bVal, va, vb, Rm, hwfA, hwfB, hBle, hmU, fun p m' hout => ?_⟩
  obtain ⟨H', hStep, hm'⟩ := hPack (aVal - bVal) p m' (fun _ => Nat.le_of_lt hResLt) hout
  exact hQ p H' m' hStep hResLt hm'

/-- Lift existing `lkNatMulSpec` directly onto `LkTwoZoneExtInv` + `LkFreshMpzStep` (ZERO re-proof
of `lk_nat_mul.body`!). -/
theorem lkAlg_natMul_twoZoneExt {rt pool a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmpz : LkHeapMpzBoundWf H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', LkFreshMpzStep H H' p (aVal * bVal) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (p, ()) m') :
    lkNatMulSpec (rt, pool, a, b, ()) m Q X := by
  obtain ⟨regs, live, rm, va, vb, Rm, hwfA, hwfB, hmU, hPack⟩ :=
    lkTwoZoneExt_liveNatPairView_unpack hmpz ha hb hm
  refine ⟨regs, live, rm, aVal, bVal, va, vb, Rm, hwfA.1, hwfB.1, hmU, fun p m' hout hLenLe => ?_⟩
  obtain ⟨H', hStep, hm'⟩ := hPack (aVal * bVal) p m' hLenLe (Or.inr hout)
  exact hQ p H' m' hStep hm'

end

/-! ## 5. Direct `#assert_std3` Audit Guards (100% of Public Declarations) -/

#assert_std3 lkMpzAddU64ViewSpec
#assert_std3 lkMpzAddMpzViewSpec
#assert_std3 lkNatSuccViewSpec
#assert_std3 lkNatAddViewSpec
#assert_std3 lkNatSubViewSpec
#assert_std3 lkMpzAddU64ViewSpec_xfree
#assert_std3 lkMpzAddMpzViewSpec_xfree
#assert_std3 lkNatSuccViewSpec_xfree
#assert_std3 lkNatAddViewSpec_xfree
#assert_std3 lkNatSubViewSpec_xfree
#assert_std3 lk_mpz_add_u64_view_wp
#assert_std3 lk_mpz_add_mpz_view_wp
#assert_std3 lk_nat_succ_view_wp
#assert_std3 lk_nat_add_view_wp
#assert_std3 lk_nat_sub_view_wp
#assert_std3 lkAlg_natSucc_twoZoneExt
#assert_std3 lkAlg_natAdd_twoZoneExt
#assert_std3 lkAlg_natSub_twoZoneExt
#assert_std3 lkAlg_natMul_twoZoneExt

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
