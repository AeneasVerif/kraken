module

public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.FiatCrypto.Sat.WeightStream
public import LeanQbe.T.Examples.FiatCrypto.Sat.SatK
import LeanQbe.T.Logic.Arith

/-!
# Soundness & DOIT Constant-Time Proofs for Track B `SatK` (`FiatCrypto.Sat.SatKSpec`)

Proves that every PHOAS combinator in `FiatCrypto.Sat.SatK` refines the pure `List Nat`
model `WS.*` in `FiatCrypto.Sat.WeightStream` bit-for-bit (`productScanRawK_spec`,
`productScanK_spec`, `addChainK_spec`, `addK_spec`, `subBorrowK_spec`, `diagonalK_spec`,
`addDiagonalK_spec`, `selectNK_spec`, `condSubK_spec`) with zero arithmetic duplication,
and satisfies `wpGen ObsSem.ct` DOIT constant-time safety (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Sat

open LeanQbe.T LeanQbe.T.SemExt

@[expose] public section

/-- Extract the `List Nat` limb values of a list of `Arg Val i64`. -/
def argVals (xs : List (Arg Val i64)) : List Nat :=
  xs.map fun a => a.val.toNat

/-- Extract the `List Nat` limb values of a list of `BitVec 64`. -/
def bvVals (xs : List (BitVec 64)) : List Nat :=
  xs.map BitVec.toNat

/-- Extract the `List (Nat × Nat)` product pairs of `List (Arg Val i64 × Arg Val i64)`. -/
def pairVals (pps : List (Arg Val i64 × Arg Val i64)) : List (Nat × Nat) :=
  pps.map fun p => (p.1.val.toNat, p.2.val.toNat)

end

public section

/-! ## 1. Limb-List Valuation Bridges (`WS.eval WS.bound64 ↔ limbsVal / limbsArg`) -/

@[simp] theorem argVals_nil : argVals [] = [] := rfl

@[simp] theorem argVals_cons (x : Arg Val i64) (xs : List (Arg Val i64)) :
    argVals (x :: xs) = x.val.toNat :: argVals xs := rfl

@[simp] theorem argVals_length (xs : List (Arg Val i64)) :
    (argVals xs).length = xs.length := List.length_map _

theorem argVals_append (xs ys : List (Arg Val i64)) :
    argVals (xs ++ ys) = argVals xs ++ argVals ys := List.map_append

theorem argVals_take (n : Nat) (xs : List (Arg Val i64)) :
    argVals (xs.take n) = (argVals xs).take n := List.map_take

theorem argVals_tail (xs : List (Arg Val i64)) :
    argVals xs.tail = (argVals xs).tail := by cases xs <;> rfl

theorem argVals_headD (xs : List (Arg Val i64)) :
    (xs.headD (.imm 0#64)).val.toNat = (argVals xs).headD 0 := by
  cases xs <;> rfl

@[simp] theorem bvVals_nil : bvVals [] = [] := rfl

@[simp] theorem bvVals_cons (x : BitVec 64) (xs : List (BitVec 64)) :
    bvVals (x :: xs) = x.toNat :: bvVals xs := rfl

@[simp] theorem bvVals_length (xs : List (BitVec 64)) :
    (bvVals xs).length = xs.length := List.length_map _

@[simp] theorem pairVals_nil : pairVals [] = [] := rfl

@[simp] theorem pairVals_cons (p : Arg Val i64 × Arg Val i64)
    (pps : List (Arg Val i64 × Arg Val i64)) :
    pairVals (p :: pps) = (p.1.val.toNat, p.2.val.toNat) :: pairVals pps := rfl

@[simp] theorem pairVals_length (pps : List (Arg Val i64 × Arg Val i64)) :
    (pairVals pps).length = pps.length := List.length_map _

theorem eval_bvVals : ∀ (xs : List (BitVec 64)),
    WS.eval WS.bound64 (bvVals xs) = limbsVal xs
  | [] => rfl
  | x :: xs => by
    change x.toNat + 2 ^ 64 * WS.eval WS.bound64 (bvVals xs) = x.toNat + 2 ^ 64 * limbsVal xs
    rw [eval_bvVals xs]

theorem eval_argVals : ∀ (xs : List (Arg Val i64)),
    WS.eval WS.bound64 (argVals xs) = limbsArg xs
  | [] => rfl
  | x :: xs => by
    change x.val.toNat + 2 ^ 64 * WS.eval WS.bound64 (argVals xs) =
      x.val.toNat + 2 ^ 64 * limbsArg xs
    rw [eval_argVals xs]

theorem bounded_bvVals : ∀ (xs : List (BitVec 64)), WS.Bounded WS.bound64 (bvVals xs)
  | [] => trivial
  | x :: xs => ⟨x.isLt, bounded_bvVals xs⟩

theorem bounded_argVals : ∀ (xs : List (Arg Val i64)), WS.Bounded WS.bound64 (argVals xs)
  | [] => trivial
  | x :: xs => ⟨x.val.isLt, bounded_argVals xs⟩

theorem limbs64_bvVals {n : Nat} {xs : List (BitVec 64)} (h : xs.length = n) :
    WS.Limbs64 n (bvVals xs) := by
  rw [WS.limbs64_iff_bounded]
  exact ⟨by simp [h], bounded_bvVals xs⟩

theorem limbs64_argVals {n : Nat} {xs : List (Arg Val i64)} (h : xs.length = n) :
    WS.Limbs64 n (argVals xs) := by
  rw [WS.limbs64_iff_bounded]
  exact ⟨by simp [h], bounded_argVals xs⟩

theorem bvVals_inj : ∀ {xs ys : List (BitVec 64)}, bvVals xs = bvVals ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [bvVals_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, bvVals_inj h.2]

/-! ## 2. Static Folding Helper Lemmas (`addcOptK` & `prodPairK`) -/

private theorem argIsZero_eq {a : Arg Val i64} (h : argIsZero a = true) :
    a.val.toNat = 0 := by
  cases a with
  | var _ => simp [argIsZero] at h
  | imm v =>
    simp only [argIsZero, beq_iff_eq] at h
    subst h; rfl

private theorem argIsPow32_eq {a : Arg Val i64} (h : argIsPow32 a = true) :
    a.val.toNat = 2 ^ 32 := by
  cases a with
  | var _ => simp [argIsPow32] at h
  | imm v =>
    simp only [argIsPow32, beq_iff_eq] at h
    subst h; decide

private theorem argIsFalse_eq {c : Arg Val .bool} (h : argIsFalse c = true) :
    c.val = false := by
  cases c with
  | var _ => simp [argIsFalse] at h
  | imm b => cases b <;> simp [argIsFalse] at h ⊢

theorem shl32_lshr32_mod_div (x : BitVec 64) :
    (x <<< (32 : Nat)).toNat = (2 ^ 32 * x.toNat) % 2 ^ 64 ∧
    (x >>> (32 : Nat)).toNat = (2 ^ 32 * x.toNat) / 2 ^ 64 := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hshl : (x <<< (32 : Nat)).toNat = (x.toNat * 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hshr : (x >>> (32 : Nat)).toNat = x.toNat / 2 ^ 32 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine ⟨by rw [hshl, Nat.mul_comm], ?_⟩
  rw [hshr]
  omega

theorem shl32_lshr32_split (x : BitVec 64) :
    (x >>> (32 : Nat)).toNat * 2 ^ 64 + (x <<< (32 : Nat)).toNat = 2 ^ 32 * x.toNat := by
  have ⟨h1, h2⟩ := shl32_lshr32_mod_div x
  rw [h1, h2]
  have hdm := Nat.mod_add_div (2 ^ 32 * x.toNat) (2 ^ 64)
  omega

theorem addcOptK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i64) (c : Arg Val .bool)
    (k : Arg Val i64 → Arg Val .bool → Expr Val Cont rs)
    (hk : ∀ (s : Arg Val i64) (co : Arg Val .bool),
      let sum := c.val.toNat + a.val.toNat + b.val.toNat
      s.val.toNat = sum % 2 ^ 64 ∧
      co.val.toNat = sum / 2 ^ 64 ∧
      co.val.toNat * 2 ^ 64 + s.val.toNat = sum →
      wp Γ Q X (k s co) m) :
    wp Γ Q X (addcOptK a b c k) m := by
  unfold addcOptK
  split
  · rename_i h
    have ⟨hb, hc⟩ := Bool.and_eq_true_iff.mp h
    refine hk a (.imm false) ?_
    have ha_lt : a.val.toNat < 2 ^ 64 := a.val.isLt
    rw [argIsZero_eq hb, argIsFalse_eq hc]
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    rw [hf]
    simp [Nat.mod_eq_of_lt ha_lt, Nat.div_eq_of_lt ha_lt]
  · split
    · rename_i h
      have ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
      refine hk b (.imm false) ?_
      have hb_lt : b.val.toNat < 2 ^ 64 := b.val.isLt
      rw [argIsZero_eq ha, argIsFalse_eq hc]
      have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
      rw [hf]
      simp [Nat.mod_eq_of_lt hb_lt, Nat.div_eq_of_lt hb_lt]
    · refine wp_addc_mk a b c _ fun s co hco => hk (.var s) (.var co) ?_
      have hs_lt : s.toNat < 2 ^ 64 := s.isLt
      have hs_var : (Arg.var s : Arg Val i64).val.toNat = s.toNat := rfl
      have hco_var : (Arg.var co : Arg Val .bool).val.toNat = co.toNat := rfl
      rw [hs_var, hco_var]
      have heq : c.val.toNat + a.val.toNat + b.val.toNat = s.toNat + 2 ^ 64 * co.toNat := by omega
      refine ⟨?_, ?_, by omega⟩
      · rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs_lt]
      · rw [heq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hs_lt, Nat.zero_add]

theorem addcOptK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a b : Arg Val i64) (c : Arg Val .bool)
    (k : Arg Val i64 → Arg Val .bool → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s co, wpGen ObsSem.ct Γ Q X (k s co) m tr) :
    wpGen ObsSem.ct Γ Q X (addcOptK a b c k) m tr := by
  unfold addcOptK
  split
  · exact hk _ _
  · split
    · exact hk _ _
    · dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, vals, Arg.val]
      exact ⟨rfl, hk _ _⟩

theorem prodPairK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x y : Arg Val i64) (k : Arg Val i64 → Arg Val i64 → Expr Val Cont rs)
    (hk : ∀ lo hi : Arg Val i64,
      let prod := x.val.toNat * y.val.toNat
      lo.val.toNat = prod % 2 ^ 64 ∧
      hi.val.toNat = prod / 2 ^ 64 ∧
      hi.val.toNat * 2 ^ 64 + lo.val.toNat = prod →
      wp Γ Q X (k lo hi) m) :
    wp Γ Q X (prodPairK x y k) m := by
  unfold prodPairK
  split
  · rename_i hz
    have hprod0 : x.val.toNat * y.val.toNat = 0 := by
      rcases Bool.or_eq_true_iff.mp hz with hx | hy
      · rw [argIsZero_eq hx, Nat.zero_mul]
      · rw [argIsZero_eq hy, Nat.mul_zero]
    refine hk (.imm 0#64) (.imm 0#64) ?_
    simp [hprod0]
  · split
    · rename_i hp32
      dsimp only [i64]
      t_wp_unfold
      refine hk (.var (y.val <<< (32 : Nat))) (.var (y.val >>> (32 : Nat))) ?_
      have hx32 := argIsPow32_eq hp32
      have ⟨h1, h2⟩ := shl32_lshr32_mod_div y.val
      have hsp := shl32_lshr32_split y.val
      have hlo : (Arg.var (y.val <<< (32 : Nat)) : Arg Val i64).val.toNat =
          (y.val <<< (32 : Nat)).toNat := rfl
      have hhi : (Arg.var (y.val >>> (32 : Nat)) : Arg Val i64).val.toNat =
          (y.val >>> (32 : Nat)).toNat := rfl
      rw [hx32, hlo, hhi]
      exact ⟨h1, h2, hsp⟩
    · split
      · rename_i hp32
        dsimp only [i64]
        t_wp_unfold
        refine hk (.var (x.val <<< (32 : Nat))) (.var (x.val >>> (32 : Nat))) ?_
        have hy32 := argIsPow32_eq hp32
        have ⟨h1, h2⟩ := shl32_lshr32_mod_div x.val
        have hsp := shl32_lshr32_split x.val
        have hlo : (Arg.var (x.val <<< (32 : Nat)) : Arg Val i64).val.toNat =
            (x.val <<< (32 : Nat)).toNat := rfl
        have hhi : (Arg.var (x.val >>> (32 : Nat)) : Arg Val i64).val.toNat =
            (x.val >>> (32 : Nat)).toNat := rfl
        rw [hy32, Nat.mul_comm x.val.toNat (2 ^ 32), hlo, hhi]
        exact ⟨h1, h2, hsp⟩
      · refine wp_umulw_mk x y _ fun lo hi hmul => hk (.var lo) (.var hi) ?_
        have hlo_lt : lo.toNat < 2 ^ 64 := lo.isLt
        have hlo : (Arg.var lo : Arg Val i64).val.toNat = lo.toNat := rfl
        have hhi : (Arg.var hi : Arg Val i64).val.toNat = hi.toNat := rfl
        rw [hlo, hhi]
        have heq : x.val.toNat * y.val.toNat = lo.toNat + 2 ^ 64 * hi.toNat := by omega
        refine ⟨?_, ?_, hmul⟩
        · rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
        · rw [heq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]

theorem prodPairK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x y : Arg Val i64) (k : Arg Val i64 → Arg Val i64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ lo hi, wpGen ObsSem.ct Γ Q X (k lo hi) m tr) :
    wpGen ObsSem.ct Γ Q X (prodPairK x y k) m tr := by
  unfold prodPairK
  split
  · exact hk _ _
  · split
    · dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat]
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial, hk _ _⟩
    · split
      · dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat]
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, trivial, hk _ _⟩
      · dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
        exact ⟨rfl, hk _ _⟩

/-! ## 3. Pure-Model Refinement & DOIT CT Theorems for All `SatK` Combinators -/

/-- Exact refinement of `WS.productScan' WS.bound64` by `productScanRawK`. -/
theorem productScanRawK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} :
    ∀ (acc : List (Arg Val i64)) (pps : List (Arg Val i64 × Arg Val i64))
      (h : Arg Val i64) (c o : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val i64 → Arg Val .bool → Arg Val .bool → Expr Val Cont rs),
      (∀ zs h' c' o',
        zs.length = pps.length →
        WS.productScan' WS.bound64 (argVals acc) (pairVals pps)
            h.val.toNat c.val.toNat o.val.toNat =
          (argVals zs, (h'.val.toNat, c'.val.toNat, o'.val.toNat)) →
        wp Γ Q X (k zs h' c' o') m) →
      wp Γ Q X (productScanRawK acc pps h c o k) m
  | _, [], h, c, o, k, hk => hk [] h c o rfl rfl
  | acc, (x, y) :: pps, h, c, o, k, hk => by
    dsimp only [productScanRawK]
    refine prodPairK_spec x y _ fun p h1 ⟨hp, hh1, _⟩ => ?_
    refine addcOptK_spec (acc.headD (.imm 0#64)) h c _ fun z1 c1 ⟨hz1, hc1, _⟩ => ?_
    refine addcOptK_spec z1 p o _ fun z o1 ⟨hz, ho1, _⟩ => ?_
    refine productScanRawK_spec acc.tail pps h1 c1 o1 _ fun zs hOut cOut oOut hlen hrec => ?_
    refine hk (z :: zs) hOut cOut oOut (by simp [hlen]) ?_
    simp only [pairVals_cons, WS.productScan', WS.tl_bound64]
    have hB : WS.bound64 0 = 2 ^ 64 := rfl
    rw [argVals_tail] at hrec
    rw [hB, ← argVals_headD, ← hh1, ← hc1, ← hz1, ← hp, ← ho1, ← hz, hrec]
    rfl

/-- Exact refinement of `WS.productScan WS.bound64` by `productScanK`. -/
theorem productScanK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (acc : List (Arg Val i64)) (pps : List (Arg Val i64 × Arg Val i64))
    (h : Arg Val i64) (c o : Arg Val .bool)
    (k : List (Arg Val i64) → Arg Val i64 → Arg Val .bool → Arg Val .bool → Expr Val Cont rs)
    (hk : ∀ zs top c1 c2,
      let (lo, hi) := WS.productScan WS.bound64 (argVals acc) (pairVals pps)
        h.val.toNat c.val.toNat o.val.toNat
      zs.length = pps.length →
      argVals zs = lo →
      (c1.val.toNat + c2.val.toNat) * 2 ^ 64 + top.val.toNat = hi →
      (hi < 2 ^ 64 → top.val.toNat = hi ∧ c1.val = false ∧ c2.val = false) →
      wp Γ Q X (k zs top c1 c2) m) :
    wp Γ Q X (productScanK acc pps h c o k) m := by
  unfold productScanK
  refine productScanRawK_spec acc pps h c o _ fun zs h' c' o' hlen hraw => ?_
  refine addcOptK_spec h' (.imm 0#64) c' _ fun h1 c1 ⟨_, _, hc1⟩ => ?_
  refine addcOptK_spec h1 (.imm 0#64) o' _ fun h2 c2 ⟨_, _, hc2⟩ => ?_
  have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
  rw [h0, Nat.add_zero] at hc1 hc2
  have hps : WS.productScan WS.bound64 (argVals acc) (pairVals pps)
      h.val.toNat c.val.toNat o.val.toNat =
      (argVals zs, h'.val.toNat + c'.val.toNat + o'.val.toNat) := by
    unfold WS.productScan
    rw [hraw]
  rw [hps] at hk
  have hsum : (c1.val.toNat + c2.val.toNat) * 2 ^ 64 + h2.val.toNat =
      h'.val.toNat + c'.val.toNat + o'.val.toNat := by
    generalize (2 : Nat) ^ 64 = B at hc1 hc2 ⊢
    grind
  refine hk zs h2 c1 c2 hlen rfl hsum fun hlt => ?_
  cases hc1b : c1.val <;> cases hc2b : c2.val
  · simp only [hc1b, hc2b, Bool.toNat_false, Nat.add_zero, Nat.zero_mul, Nat.zero_add] at hsum
    exact ⟨hsum, rfl, rfl⟩
  · simp only [hc1b, hc2b, Bool.toNat_false, Bool.toNat_true] at hsum; omega
  · simp only [hc1b, hc2b, Bool.toNat_false, Bool.toNat_true] at hsum; omega
  · simp only [hc1b, hc2b, Bool.toNat_true] at hsum; omega

/-- Exact refinement of `WS.add' WS.bound64` by `addChainK`. -/
theorem addChainK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} :
    ∀ (as bs : List (Arg Val i64)) (cin : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val .bool → Expr Val Cont rs),
      (∀ ss co,
        ss.length = as.length →
        WS.add' WS.bound64 cin.val.toNat (argVals as) (argVals bs) = (argVals ss, co.val.toNat) →
        wp Γ Q X (k ss co) m) →
      wp Γ Q X (addChainK as bs cin k) m
  | [], _, cin, k, hk => hk [] cin rfl rfl
  | a :: as, bs, cin, k, hk => by
    dsimp only [addChainK]
    refine addcOptK_spec a (bs.headD (.imm 0#64)) cin _ fun s c' ⟨hs, hc', _⟩ => ?_
    refine addChainK_spec as bs.tail c' _ fun ss co hlen hrec => ?_
    refine hk (s :: ss) co (by simp [hlen]) ?_
    simp only [argVals_cons, WS.add', WS.tl_bound64]
    have hB : WS.bound64 0 = 2 ^ 64 := rfl
    rw [argVals_tail] at hrec
    rw [hB, ← argVals_headD, ← hc', ← hs, hrec]

/-- Exact refinement of `WS.add' WS.bound64 0` by `addK`. -/
theorem addK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (as bs : List (Arg Val i64))
    (k : List (Arg Val i64) → Arg Val .bool → Expr Val Cont rs)
    (hk : ∀ ss co,
      ss.length = as.length →
      WS.add' WS.bound64 0 (argVals as) (argVals bs) = (argVals ss, co.val.toNat) →
      wp Γ Q X (k ss co) m) :
    wp Γ Q X (addK as bs k) m :=
  addChainK_spec as bs (.imm false) k hk

/-- Exact refinement of `WS.subBorrow WS.bound64` by `subBorrowK`. -/
theorem subBorrowK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} :
    ∀ (as bs : List (Arg Val i64)) (bin : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val .bool → Expr Val Cont rs),
      (∀ ds bo,
        ds.length = as.length →
        WS.subBorrow WS.bound64 bin.val (argVals as) (argVals bs) = (argVals ds, bo.val) →
        wp Γ Q X (k ds bo) m) →
      wp Γ Q X (subBorrowK as bs bin k) m
  | [], _, bin, k, hk => hk [] bin rfl rfl
  | a :: as, bs, bin, k, hk => by
    dsimp only [subBorrowK]
    refine wp_subb_mk a (bs.headD (.imm 0#64)) bin _ fun d bo hbo => ?_
    have ha_lt : a.val.toNat < 2 ^ 64 := a.val.isLt
    have hb_lt : (bs.headD (.imm 0#64)).val.toNat < 2 ^ 64 := (bs.headD (.imm 0#64)).val.isLt
    have hd_lt : d.toNat < 2 ^ 64 := d.isLt
    have hbo_eq : bo = decide (a.val.toNat < (bs.headD (.imm 0#64)).val.toNat + bin.val.toNat) := by
      cases bo <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.one_mul,
        Nat.add_zero] at hbo
      · exact (decide_eq_false (by omega)).symm
      · exact (decide_eq_true (by omega)).symm
    have hd_eq : d.toNat =
        (a.val.toNat + bo.toNat * 2 ^ 64) -
          ((bs.headD (.imm 0#64)).val.toNat + bin.val.toNat) := by
      omega
    refine subBorrowK_spec as bs.tail (.var bo) _ fun ds bout hlen hrec => ?_
    refine hk (.var d :: ds) bout (by simp [hlen]) ?_
    simp only [argVals_cons, WS.subBorrow, WS.tl_bound64]
    have hB : WS.bound64 0 = 2 ^ 64 := rfl
    have hbo_var : (Arg.var bo : Arg Val .bool).val = bo := rfl
    have hd_var : (Arg.var d : Arg Val i64).val.toNat = d.toNat := rfl
    rw [hbo_var, argVals_tail] at hrec
    rw [hB, ← argVals_headD, ← hbo_eq, hrec, hd_var, hd_eq]

/-- Exact refinement of `WS.diagonal (2^64)` by `diagonalK`. -/
theorem diagonalK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} :
    ∀ (xs : List (Arg Val i64)) (k : List (Arg Val i64) → Expr Val Cont rs),
      (∀ ds,
        ds.length = 2 * xs.length →
        argVals ds = WS.diagonal (2 ^ 64) ((argVals xs).map fun x => (x, x)) →
        wp Γ Q X (k ds) m) →
      wp Γ Q X (diagonalK xs k) m
  | [], k, hk => hk [] rfl rfl
  | x :: xs, k, hk => by
    dsimp only [diagonalK]
    refine wp_umulw_mk x x _ fun lo hi hmul => ?_
    refine diagonalK_spec xs _ fun rest hlen hval => ?_
    refine hk (.var lo :: .var hi :: rest) (by simp [hlen]; omega) ?_
    have hlo_lt : lo.toNat < 2 ^ 64 := lo.isLt
    have heq : x.val.toNat * x.val.toNat = lo.toNat + 2 ^ 64 * hi.toNat := by omega
    have hmod : (x.val.toNat * x.val.toNat) % 2 ^ 64 = lo.toNat := by
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
    have hdiv : (x.val.toNat * x.val.toNat) / 2 ^ 64 = hi.toNat := by
      rw [heq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
    simp only [argVals_cons, List.map_cons, WS.diagonal]
    have hlo_v : (Arg.var lo : Arg Val i64).val.toNat = lo.toNat := rfl
    have hhi_v : (Arg.var hi : Arg Val i64).val.toNat = hi.toNat := rfl
    rw [hlo_v, hhi_v, hval, hmod, hdiv]

/-- Exact refinement of `WS.addDiagonal (2^64)` by `addDiagonalK`. -/
theorem addDiagonalK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} :
    ∀ (acc xs : List (Arg Val i64)) (cin : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val .bool → Expr Val Cont rs),
      (∀ ss co,
        ss.length = 2 * xs.length →
        WS.addDiagonal (2 ^ 64) (argVals acc) (argVals xs) cin.val.toNat =
          (argVals ss, co.val.toNat) →
        wp Γ Q X (k ss co) m) →
      wp Γ Q X (addDiagonalK acc xs cin k) m
  | _, [], cin, k, hk => hk [] cin rfl rfl
  | acc, x :: xs, cin, k, hk => by
    dsimp only [addDiagonalK]
    refine wp_umulw_mk x x _ fun lo hi hmul => ?_
    have hlo_lt : lo.toNat < 2 ^ 64 := lo.isLt
    have heq : x.val.toNat * x.val.toNat = lo.toNat + 2 ^ 64 * hi.toNat := by omega
    have hmod : (x.val.toNat * x.val.toNat) % 2 ^ 64 = lo.toNat := by
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
    have hdiv : (x.val.toNat * x.val.toNat) / 2 ^ 64 = hi.toNat := by
      rw [heq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
    refine addcOptK_spec (acc.headD (.imm 0#64)) (.var lo) cin _ fun s0 c0 ⟨hs0, hc0, _⟩ => ?_
    refine addcOptK_spec (acc.tail.headD (.imm 0#64)) (.var hi) c0 _ fun s1 c1 ⟨hs1, hc1, _⟩ => ?_
    refine addDiagonalK_spec acc.tail.tail xs c1 _ fun rest co hlen hrec => ?_
    refine hk (s0 :: s1 :: rest) co (by simp [hlen]; omega) ?_
    have hlo_v : (Arg.var lo : Arg Val i64).val.toNat = lo.toNat := rfl
    have hhi_v : (Arg.var hi : Arg Val i64).val.toNat = hi.toNat := rfl
    rw [hlo_v] at hs0 hc0
    rw [hhi_v] at hs1 hc1
    have ha0 : (acc.headD (.imm 0#64)).val.toNat = (argVals acc).headD 0 := argVals_headD acc
    have ha1 : (acc.tail.headD (.imm 0#64)).val.toNat = (argVals acc).tail.headD 0 := by
      rw [← argVals_tail]; exact argVals_headD acc.tail
    have htt : argVals acc.tail.tail = (argVals acc).tail.tail := by
      rw [argVals_tail, argVals_tail]
    simp only [argVals_cons, WS.addDiagonal]
    rw [← htt, ← ha0, ← ha1, hmod, hdiv, ← hc0, ← hs0, ← hc1, ← hs1, hrec]

/-- Exact refinement of `WS.select'` by `selectNK`. -/
theorem selectNK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (cond : Arg Val .bool) :
    ∀ (ts es : List (Arg Val i64)) (k : List (BitVec 64) → Expr Val Cont rs),
      ts.length = es.length →
      (∀ zs : List (BitVec 64),
        zs.length = ts.length →
        bvVals zs = WS.select' cond.val (argVals ts) (argVals es) →
        zs = (if cond.val then ts else es).map Arg.val →
        wp Γ Q X (k zs) m) →
      wp Γ Q X (selectNK cond ts es k) m
  | [], [], k, _, hk => hk [] rfl rfl (by cases cond.val <;> rfl)
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | t :: ts, e :: es, k, hlen, hk => by
    dsimp only [selectNK]
    t_wp_unfold
    refine selectNK_spec cond ts es _ (by simp at hlen; exact hlen) fun zs hzl hzb hzv => ?_
    refine hk ((if cond.val then t.val else e.val) :: zs) (by simp [hzl]) ?_ ?_
    · simp only [bvVals_cons, argVals_cons, WS.select', hzb]
      cases cond.val <;> rfl
    · cases h : cond.val <;> simp [h] at hzv ⊢ <;> exact hzv

/-- Exact refinement of `(WS.condSub WS.bound64).take outLen` by `condSubK`. -/
theorem condSubK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (outLen : Nat) (as bs : List (Arg Val i64))
    (hout : outLen ≤ as.length) (hbs : bs.length ≤ as.length)
    (k : List (BitVec 64) → Expr Val Cont rs)
    (hk : ∀ zs : List (BitVec 64),
      zs.length = outLen →
      bvVals zs = (WS.condSub WS.bound64 (argVals as) (argVals bs)).take outLen →
      wp Γ Q X (k zs) m) :
    wp Γ Q X (condSubK outLen as bs k) m := by
  unfold condSubK
  refine subBorrowK_spec as bs (.imm false) _ fun ds bo hdlen hsub => ?_
  have hf : (Arg.imm false : Arg Val .bool).val = false := rfl
  rw [hf] at hsub
  refine selectNK_spec bo (as.take outLen) (ds.take outLen) k
    (by simp [List.length_take_of_le hout, List.length_take_of_le (hdlen ▸ hout)])
    fun zs hzlen hzb _ => ?_
  refine hk zs (by simpa [List.length_take_of_le hout] using hzlen) ?_
  rw [hzb, argVals_take, argVals_take]
  have hmax : max (argVals as).length (argVals bs).length = (argVals as).length := by
    simp only [argVals_length]; exact Nat.max_eq_left hbs
  have hrep : (argVals as).length - (argVals as).length = 0 := Nat.sub_self _
  unfold WS.condSub
  dsimp only
  rw [hmax, hrep, List.replicate_zero, List.append_nil, hsub]
  dsimp only
  have hsel_main := WS.select'_correct bo.val (argVals as) (argVals ds) (by simp [hdlen])
  have hsel_take := WS.select'_correct bo.val ((argVals as).take outLen) ((argVals ds).take outLen)
    (by simp [hdlen])
  rw [hsel_main, hsel_take]
  cases bo.val <;> rfl

/-- Value corollary for `condSubK` when `eval bs < 2^(64*outLen)` and
`eval as < eval bs + 2^(64*outLen)`. -/
theorem condSubK_val_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (outLen : Nat) (as bs : List (Arg Val i64))
    (hout : outLen ≤ as.length) (hbs : bs.length ≤ as.length)
    (hltB : limbsArg bs < 2 ^ (64 * outLen))
    (hltSub : limbsArg as < limbsArg bs + 2 ^ (64 * outLen))
    (k : List (BitVec 64) → Expr Val Cont rs)
    (hk : ∀ zs : List (BitVec 64),
      zs.length = outLen →
      limbsVal zs =
        (if limbsArg as < limbsArg bs then limbsArg as else limbsArg as - limbsArg bs) →
      wp Γ Q X (k zs) m) :
    wp Γ Q X (condSubK outLen as bs k) m := by
  refine condSubK_spec outLen as bs hout hbs k fun zs hlen hzb => ?_
  refine hk zs hlen ?_
  rw [← eval_bvVals, hzb]
  have ⟨hbnd, hev⟩ := WS.eval_condsub WS.bound64_pos (bounded_argVals as) (bounded_argVals bs)
  rw [eval_argVals, eval_argVals] at hev
  have hcs_len : (WS.condSub WS.bound64 (argVals as) (argVals bs)).length = as.length := by
    rw [WS.length_condsub, argVals_length, argVals_length, Nat.max_eq_left hbs]
  have hcs_lt : WS.eval WS.bound64 (WS.condSub WS.bound64 (argVals as) (argVals bs)) <
      WS.weight WS.bound64 outLen := by
    rw [WS.weight_bound64, hev]
    split <;> omega
  have hmod := WS.eval_firstn WS.bound64 outLen (WS.condSub WS.bound64 (argVals as) (argVals bs))
  have htake_lt : WS.eval WS.bound64
      ((WS.condSub WS.bound64 (argVals as) (argVals bs)).take outLen) <
      WS.weight WS.bound64 outLen := by
    have htb := WS.bounded_take WS.bound64 outLen _ hbnd
    have htl : ((WS.condSub WS.bound64 (argVals as) (argVals bs)).take outLen).length = outLen :=
      List.length_take_of_le (by rw [hcs_len]; exact hout)
    simpa [htl] using WS.bounded_eval_lt WS.bound64_pos htb
  rw [Nat.mod_eq_of_lt htake_lt, Nat.mod_eq_of_lt hcs_lt] at hmod
  rw [hmod, hev]

/-! ## 4. DOIT Constant-Time (`wpGen ObsSem.ct`) Theorems -/

theorem productScanRawK_len_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} :
    ∀ (acc : List (Arg Val i64)) (pps : List (Arg Val i64 × Arg Val i64))
      (h : Arg Val i64) (c o : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val i64 → Arg Val .bool → Arg Val .bool →
        Expr Val (ContG LeakTrace) rs),
      (∀ zs h' c' o', zs.length = pps.length → wpGen ObsSem.ct Γ Q X (k zs h' c' o') m tr) →
      wpGen ObsSem.ct Γ Q X (productScanRawK acc pps h c o k) m tr
  | _, [], _, _, _, _, hk => hk _ _ _ _ rfl
  | acc, (x, y) :: pps, h, c, o, k, hk => by
    dsimp only [productScanRawK]
    exact prodPairK_ct x y _ fun p h' =>
      addcOptK_ct _ h c _ fun z1 c' =>
        addcOptK_ct z1 p o _ fun z o' =>
          productScanRawK_len_ct acc.tail pps h' c' o' _ fun zs hO cO oO hlen =>
            hk (z :: zs) hO cO oO (by simp [hlen])

theorem productScanRawK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (acc : List (Arg Val i64)) (pps : List (Arg Val i64 × Arg Val i64))
    (h : Arg Val i64) (c o : Arg Val .bool)
    (k : List (Arg Val i64) → Arg Val i64 → Arg Val .bool → Arg Val .bool →
      Expr Val (ContG LeakTrace) rs)
    (hk : ∀ zs h' c' o', wpGen ObsSem.ct Γ Q X (k zs h' c' o') m tr) :
    wpGen ObsSem.ct Γ Q X (productScanRawK acc pps h c o k) m tr :=
  productScanRawK_len_ct acc pps h c o k fun zs h' c' o' _ => hk zs h' c' o'

theorem productScanK_len_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (acc : List (Arg Val i64)) (pps : List (Arg Val i64 × Arg Val i64))
    (h : Arg Val i64) (c o : Arg Val .bool)
    (k : List (Arg Val i64) → Arg Val i64 → Arg Val .bool → Arg Val .bool →
      Expr Val (ContG LeakTrace) rs)
    (hk : ∀ zs top c1 c2, zs.length = pps.length →
      wpGen ObsSem.ct Γ Q X (k zs top c1 c2) m tr) :
    wpGen ObsSem.ct Γ Q X (productScanK acc pps h c o k) m tr := by
  unfold productScanK
  exact productScanRawK_len_ct acc pps h c o _ fun zs h' c' o' hlen =>
    addcOptK_ct h' _ c' _ fun h1 c1 =>
      addcOptK_ct h1 _ o' _ fun h2 c2 => hk zs h2 c1 c2 hlen

theorem productScanK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (acc : List (Arg Val i64)) (pps : List (Arg Val i64 × Arg Val i64))
    (h : Arg Val i64) (c o : Arg Val .bool)
    (k : List (Arg Val i64) → Arg Val i64 → Arg Val .bool → Arg Val .bool →
      Expr Val (ContG LeakTrace) rs)
    (hk : ∀ zs top c1 c2, wpGen ObsSem.ct Γ Q X (k zs top c1 c2) m tr) :
    wpGen ObsSem.ct Γ Q X (productScanK acc pps h c o k) m tr :=
  productScanK_len_ct acc pps h c o k fun zs top c1 c2 _ => hk zs top c1 c2

theorem addChainK_len_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} :
    ∀ (as bs : List (Arg Val i64)) (cin : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val .bool → Expr Val (ContG LeakTrace) rs),
      (∀ ss co, ss.length = as.length → wpGen ObsSem.ct Γ Q X (k ss co) m tr) →
      wpGen ObsSem.ct Γ Q X (addChainK as bs cin k) m tr
  | [], _, _, _, hk => hk _ _ rfl
  | a :: as, bs, cin, k, hk => by
    dsimp only [addChainK]
    exact addcOptK_ct a _ cin _ fun s c' =>
      addChainK_len_ct as bs.tail c' _ fun ss co hlen => hk (s :: ss) co (by simp [hlen])

theorem addChainK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (as bs : List (Arg Val i64)) (cin : Arg Val .bool)
    (k : List (Arg Val i64) → Arg Val .bool → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ ss co, wpGen ObsSem.ct Γ Q X (k ss co) m tr) :
    wpGen ObsSem.ct Γ Q X (addChainK as bs cin k) m tr :=
  addChainK_len_ct as bs cin k fun ss co _ => hk ss co

theorem addK_len_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (as bs : List (Arg Val i64))
    (k : List (Arg Val i64) → Arg Val .bool → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ ss co, ss.length = as.length → wpGen ObsSem.ct Γ Q X (k ss co) m tr) :
    wpGen ObsSem.ct Γ Q X (addK as bs k) m tr :=
  addChainK_len_ct as bs (.imm false) k hk

theorem addK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (as bs : List (Arg Val i64))
    (k : List (Arg Val i64) → Arg Val .bool → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ ss co, wpGen ObsSem.ct Γ Q X (k ss co) m tr) :
    wpGen ObsSem.ct Γ Q X (addK as bs k) m tr :=
  addChainK_ct as bs (.imm false) k hk

theorem subBorrowK_len_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} :
    ∀ (as bs : List (Arg Val i64)) (bin : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val .bool → Expr Val (ContG LeakTrace) rs),
      (∀ ds bo, ds.length = as.length → wpGen ObsSem.ct Γ Q X (k ds bo) m tr) →
      wpGen ObsSem.ct Γ Q X (subBorrowK as bs bin k) m tr
  | [], _, _, _, hk => hk _ _ rfl
  | _ :: as, bs, bin, k, hk => by
    dsimp only [subBorrowK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
    exact ⟨rfl, subBorrowK_len_ct as bs.tail _ _ fun ds bo hlen =>
      hk (_ :: ds) bo (by simp [hlen])⟩

theorem subBorrowK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (as bs : List (Arg Val i64)) (bin : Arg Val .bool)
    (k : List (Arg Val i64) → Arg Val .bool → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ ds bo, wpGen ObsSem.ct Γ Q X (k ds bo) m tr) :
    wpGen ObsSem.ct Γ Q X (subBorrowK as bs bin k) m tr :=
  subBorrowK_len_ct as bs bin k fun ds bo _ => hk ds bo

theorem diagonalK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} :
    ∀ (xs : List (Arg Val i64)) (k : List (Arg Val i64) → Expr Val (ContG LeakTrace) rs),
      (∀ ds, wpGen ObsSem.ct Γ Q X (k ds) m tr) →
      wpGen ObsSem.ct Γ Q X (diagonalK xs k) m tr
  | [], _, hk => hk []
  | _ :: xs, k, hk => by
    dsimp only [diagonalK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
    exact ⟨rfl, diagonalK_ct xs _ fun rest => hk (_ :: _ :: rest)⟩

theorem addDiagonalK_len_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} :
    ∀ (acc xs : List (Arg Val i64)) (cin : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val .bool → Expr Val (ContG LeakTrace) rs),
      (∀ ss co, ss.length = 2 * xs.length → wpGen ObsSem.ct Γ Q X (k ss co) m tr) →
      wpGen ObsSem.ct Γ Q X (addDiagonalK acc xs cin k) m tr
  | _, [], _, _, hk => hk _ _ rfl
  | acc, _ :: xs, cin, k, hk => by
    dsimp only [addDiagonalK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
    exact ⟨rfl, addcOptK_ct _ _ cin _ fun s0 c0 =>
      addcOptK_ct _ _ c0 _ fun s1 c1 =>
        addDiagonalK_len_ct acc.tail.tail xs c1 _ fun rest co hlen =>
          hk (s0 :: s1 :: rest) co (by simp [hlen]; omega)⟩

theorem addDiagonalK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (acc xs : List (Arg Val i64)) (cin : Arg Val .bool)
    (k : List (Arg Val i64) → Arg Val .bool → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ ss co, wpGen ObsSem.ct Γ Q X (k ss co) m tr) :
    wpGen ObsSem.ct Γ Q X (addDiagonalK acc xs cin k) m tr :=
  addDiagonalK_len_ct acc xs cin k fun ss co _ => hk ss co

theorem selectNK_len_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (cond : Arg Val .bool) :
    ∀ (ts es : List (Arg Val i64)) (k : List (BitVec 64) → Expr Val (ContG LeakTrace) rs),
      ts.length = es.length →
      (∀ zs, zs.length = ts.length → wpGen ObsSem.ct Γ Q X (k zs) m tr) →
      wpGen ObsSem.ct Γ Q X (selectNK cond ts es k) m tr
  | [], [], _, _, hk => hk [] rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: ts, _ :: es, k, h, hk => by
    dsimp only [selectNK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
      Bool.not_false]
    exact ⟨rfl, selectNK_len_ct cond ts es _ (by simp at h; exact h) fun zs hlen =>
      hk (_ :: zs) (by simp [hlen])⟩

theorem selectNK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (cond : Arg Val .bool) :
    ∀ (ts es : List (Arg Val i64)) (k : List (BitVec 64) → Expr Val (ContG LeakTrace) rs),
      (∀ zs, wpGen ObsSem.ct Γ Q X (k zs) m tr) →
      wpGen ObsSem.ct Γ Q X (selectNK cond ts es k) m tr
  | [], _, _, hk => hk []
  | _ :: _, [], _, hk => hk []
  | _ :: ts, _ :: es, k, hk => by
    dsimp only [selectNK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
      Bool.not_false]
    exact ⟨rfl, selectNK_ct cond ts es _ fun zs => hk (_ :: zs)⟩

theorem condSubK_len_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (outLen : Nat) (as bs : List (Arg Val i64)) (hout : outLen ≤ as.length)
    (k : List (BitVec 64) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ zs, zs.length = outLen → wpGen ObsSem.ct Γ Q X (k zs) m tr) :
    wpGen ObsSem.ct Γ Q X (condSubK outLen as bs k) m tr := by
  unfold condSubK
  refine subBorrowK_len_ct as bs (.imm false) _ fun ds bo hdlen => ?_
  refine selectNK_len_ct bo (as.take outLen) (ds.take outLen) k
    (by simp [List.length_take_of_le hout, List.length_take_of_le (hdlen ▸ hout)])
    fun zs hzlen => hk zs (by simpa [List.length_take_of_le hout] using hzlen)

theorem condSubK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (outLen : Nat) (as bs : List (Arg Val i64))
    (k : List (BitVec 64) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ zs, wpGen ObsSem.ct Γ Q X (k zs) m tr) :
    wpGen ObsSem.ct Γ Q X (condSubK outLen as bs k) m tr := by
  unfold condSubK
  exact subBorrowK_ct as bs (.imm false) _ fun ds bo =>
    selectNK_ct bo (as.take outLen) (ds.take outLen) k hk

end

end LeanQbe.T.Examples.FiatCrypto.Sat
