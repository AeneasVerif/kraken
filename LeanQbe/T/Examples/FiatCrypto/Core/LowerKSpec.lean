module

public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.Wf
public import LeanQbe.T.Examples.FiatCrypto.Core.LowerK

/-!
# Soundness of Memoized Direct-to-PHOAS Lowering (`FiatCrypto.Core.LowerKSpec`)

Proves `lowerK_spec`, `lowerSchedK_spec`, `lowerListK_spec`, and `lowerListSchedK_spec`:
any interval-checked expression tree `E` (under arbitrary untrusted schedule `order`,
commutative flip list `swap`, and per-use `reload` mode) lowers to a PHOAS `Expr` whose
weakest precondition yields a `Slot Val` equal to `e.eval ρ` without mutating memory.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Core

open LeanQbe.T

/-! ## 1. Semantic Predicates -/

/-- Exact natural-number value represented by a lowered `Slot Val`. -/
@[expose] public def Slot.val : Slot Val → Nat
  | .k c => c.toNat
  | .w x => x.toNat
  | .d lo hi => lo.toNat + W64 * hi.toNat

/-- Whether a `Slot` uses a 128-bit double-word representation. -/
@[expose] public def Slot.isDouble {V : Ty → Type} : Slot V → Bool
  | .d _ _ => true
  | _ => false

/-- Memory precondition for input limbs: every active input index `i` (with valid `< 2^64`
bound in `B`) resolves to a `(ptr, limbOff)` whose 64-bit word in memory equals `ρ i`. -/
@[expose] public def InputsAt (B : Nat → Nat × Nat) (ins : List (BitVec 64 × Nat))
    (ρ : Nat → Nat) (m : Mem 64) : Prop :=
  ∀ i, (B i).1 ≤ (B i).2 → (B i).2 < W64 →
    ∃ p off, ins[i]? = some (p, off) ∧
      loadVal m i64 (p + BitVec.ofNat 64 (8 * off)) = some (BitVec.ofNat 64 (ρ i))

/-- Cache invariant: every cached `(e, r, s)` entry has `e.rng B = some r`, exact value
`(s.val : Int) = e.eval ρ`, and width tag matching `W64 ≤ r.2`. -/
@[expose] public def CacheOk (B : Nat → Nat × Nat) (ρ : Nat → Nat) (cache : Cache Val) : Prop :=
  ∀ e r s, (e, r, s) ∈ cache →
    e.rng B = some r ∧ (s.val : Int) = e.eval ρ ∧ s.isDouble = decide (W64 ≤ r.2)

public theorem CacheOk.nil (B : Nat → Nat × Nat) (ρ : Nat → Nat) : CacheOk B ρ [] :=
  fun _ _ _ h => nomatch h

private theorem Cache.lookup_mem {V : Ty → Type} {cache : Cache V} {e : E} {r : Nat × Nat}
    {s : Slot V} (h : Cache.lookup cache e = some (r, s)) : (e, r, s) ∈ cache := by
  induction cache with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨e', r', s'⟩
    dsimp only [Cache.lookup] at h
    cases hbeq : E.beq e' e with
    | true =>
      rw [hbeq, ite_eq_left rfl] at h
      injection h with h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [E.eq_of_beq hbeq]
      exact List.Mem.head tl
    | false =>
      rw [hbeq, ite_eq_right Bool.false_ne_true] at h
      exact List.Mem.tail _ (ih h)

private theorem Slot.loArg_val_of_not_double {s : Slot Val} (h : s.isDouble = false) :
    s.loArg.val.toNat = s.val := by
  cases s with
  | k _ | w _ => rfl
  | d _ _ => exact Bool.noConfusion h

/-! ## 2. BitVec & Emitter `wp` Lemmas -/

private theorem bv_and_mask_toNat (x : BitVec 64) {sh : Nat} (hsh : sh < 64) :
    (x &&& BitVec.ofNat 64 (2 ^ sh - 1)).toNat = x.toNat % 2 ^ sh := by
  have hp : 2 ^ sh < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hsh
  have hm : (BitVec.ofNat 64 (2 ^ sh - 1)).toNat = 2 ^ sh - 1 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_and, hm]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat sh

private theorem bv_fshr64_toNat (hi lo : BitVec 64) {sh : Nat} (hsh : sh < 64)
    (hfit : (lo.toNat + W64 * hi.toNat) / 2 ^ sh < W64) :
    (((hi ++ lo) >>> ((BitVec.ofNat 64 sh).toNat % 64)).extractLsb' 0 64).toNat =
      (lo.toNat + W64 * hi.toNat) / 2 ^ sh := by
  have hsh_lt : sh < 2 ^ 64 := by omega
  have hsh_mod : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsh_lt, Nat.mod_eq_of_lt hsh]
  rw [hsh_mod]
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    BitVec.toNat_append, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have happ : hi.toNat <<< 64 ||| lo.toNat = lo.toNat + W64 * hi.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi64 : i < 64
    · have hnot : ¬ (64 ≤ i) := by omega
      simp only [decide_eq_false hnot, Bool.false_and, Bool.false_or]
      dsimp only [W64]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ 64 = 2 ^ i * 2 ^ (64 - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have h2 : 2 ∣ 2 ^ (64 - i) := by
        have hpos : 1 ≤ 64 - i := by omega
        rw [show 64 - i = 1 + (64 - i - 1) by omega, Nat.pow_add, Nat.pow_one]
        exact Nat.dvd_mul_right 2 _
      rw [hpow, Nat.mul_assoc, Nat.mul_comm (2 ^ i),
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
      obtain ⟨q, hq⟩ := h2
      rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, hq, Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
    · have hge : 64 ≤ i := by omega
      have hlo0 : lo.toNat.testBit i = false := by
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) hge)
      simp only [decide_eq_true hge, Bool.true_and, hlo0, Bool.or_false]
      dsimp only [W64]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ i = 2 ^ 64 * 2 ^ (i - 64) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ 64),
        Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt lo.isLt, Nat.zero_add]
  rw [happ]
  exact Nat.mod_eq_of_lt hfit

private theorem emitLoadLimb_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {off : Nat} {k : BitVec 64 → Expr Val Cont rs}
    (hload : loadVal m i64 (p + BitVec.ofNat 64 (8 * off)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (emitLoadLimb p off k) m := by
  dsimp only [emitLoadLimb]
  by_cases hoff : off = 0
  · subst hoff
    have h0 : p + BitVec.ofNat 64 (8 * 0) = p := BitVec.add_zero p
    rw [h0] at hload
    exact ⟨v, hload, hk⟩
  · rw [ite_eq_right (fun h => hoff (beq_iff_eq.mp h))]
    exact ⟨v, hload, hk⟩

private theorem emitAddW_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {sa sb : Slot Val} {k : Slot Val → Expr Val Cont rs}
    (ha : sa.isDouble = false) (hb : sb.isDouble = false)
    (hfit : sa.val + sb.val < W64)
    (hk : ∀ s : Slot Val, s.val = sa.val + sb.val → s.isDouble = false → wp Γ Q X (k s) m) :
    wp Γ Q X (emitAddW sa sb k) m := by
  cases sa with
  | d _ _ => exact Bool.noConfusion ha
  | k ca =>
    cases sb with
    | d _ _ => exact Bool.noConfusion hb
    | k cb =>
      refine hk (.k (ca + cb)) ?_ rfl
      dsimp only [Slot.val] at hfit ⊢
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt hfit
    | w xb =>
      refine hk (.w (ca + xb)) ?_ rfl
      dsimp only [Slot.val] at hfit ⊢
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt hfit
  | w xa =>
    cases sb with
    | d _ _ => exact Bool.noConfusion hb
    | k cb =>
      refine hk (.w (xa + cb)) ?_ rfl
      dsimp only [Slot.val] at hfit ⊢
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt hfit
    | w xb =>
      refine hk (.w (xa + xb)) ?_ rfl
      dsimp only [Slot.val] at hfit ⊢
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt hfit

private theorem emitAddD_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {sa sb : Slot Val} {k : Slot Val → Expr Val Cont rs}
    (hfit : sa.val + sb.val < W128)
    (hk : ∀ s : Slot Val, s.val = sa.val + sb.val → s.isDouble = true → wp Γ Q X (k s) m) :
    wp Γ Q X (emitAddD sa sb k) m := by
  have hdrop : ∀ {co : Bool} {hi lo target : Nat},
      co.toNat * W128 + (lo + W64 * hi) = target → target < W128 → lo + W64 * hi = target := by
    intro co hi lo target heq hlt
    cases co with
    | false => simpa using heq
    | true => simp at heq; omega
  have hW128 : W64 * W64 = W128 := by decide
  cases sa with
  | d loa hia =>
    cases sb with
    | d lob hib =>
      unfold emitAddD
      refine wp_addc_mk _ _ _ _ fun lo c hc => ?_
      refine wp_addc_mk _ _ _ _ fun hi co hco => ?_
      refine hk (.d lo hi) ?_ rfl
      dsimp only [Slot.loArg, Arg.val] at hc hco
      simp only [Bool.toNat_false, Nat.add_zero] at hc hco
      have halg : co.toNat * W128 + (lo.toNat + W64 * hi.toNat) =
          (loa.toNat + W64 * hia.toNat) + (lob.toNat + W64 * hib.toNat) := by
        rw [← hW128]
        change _ = _ at hc hco
        have hc' : c.toNat * W64 + lo.toNat = loa.toNat + lob.toNat := hc
        have hco' : co.toNat * W64 + hi.toNat = hia.toNat + hib.toNat + c.toNat := hco
        grind
      exact hdrop halg hfit
    | k cb =>
      unfold emitAddD
      refine wp_addc_mk _ _ _ _ fun lo c hc => ?_
      refine wp_addc_mk _ _ _ _ fun hi co hco => ?_
      refine hk (.d lo hi) ?_ rfl
      dsimp only [Slot.loArg, Arg.val] at hc hco
      simp only [Bool.toNat_false, Nat.add_zero, BitVec.toNat_ofNat] at hc hco
      have halg : co.toNat * W128 + (lo.toNat + W64 * hi.toNat) =
          (loa.toNat + W64 * hia.toNat) + cb.toNat := by
        rw [← hW128]
        have hc' : c.toNat * W64 + lo.toNat = loa.toNat + cb.toNat := hc
        have hco' : co.toNat * W64 + hi.toNat = hia.toNat + 0 + c.toNat := hco
        grind
      exact hdrop halg hfit
    | w xb =>
      unfold emitAddD
      refine wp_addc_mk _ _ _ _ fun lo c hc => ?_
      refine wp_addc_mk _ _ _ _ fun hi co hco => ?_
      refine hk (.d lo hi) ?_ rfl
      dsimp only [Slot.loArg, Arg.val] at hc hco
      simp only [Bool.toNat_false, Nat.add_zero, BitVec.toNat_ofNat] at hc hco
      have halg : co.toNat * W128 + (lo.toNat + W64 * hi.toNat) =
          (loa.toNat + W64 * hia.toNat) + xb.toNat := by
        rw [← hW128]
        have hc' : c.toNat * W64 + lo.toNat = loa.toNat + xb.toNat := hc
        have hco' : co.toNat * W64 + hi.toNat = hia.toNat + 0 + c.toNat := hco
        grind
      exact hdrop halg hfit
  | k ca =>
    cases sb with
    | d lob hib =>
      unfold emitAddD
      refine wp_addc_mk _ _ _ _ fun lo c hc => ?_
      refine wp_addc_mk _ _ _ _ fun hi co hco => ?_
      refine hk (.d lo hi) ?_ rfl
      dsimp only [Slot.loArg, Arg.val] at hc hco
      simp only [Bool.toNat_false, Nat.add_zero, BitVec.toNat_ofNat] at hc hco
      have halg : co.toNat * W128 + (lo.toNat + W64 * hi.toNat) =
          ca.toNat + (lob.toNat + W64 * hib.toNat) := by
        rw [← hW128]
        have hc' : c.toNat * W64 + lo.toNat = lob.toNat + ca.toNat := hc
        have hco' : co.toNat * W64 + hi.toNat = hib.toNat + 0 + c.toNat := hco
        grind
      exact hdrop halg hfit
    | k cb =>
      unfold emitAddD
      refine wp_addc_mk _ _ _ _ fun lo c hc => ?_
      refine hk (.d lo (BitVec.ofNat 64 c.toNat)) ?_ rfl
      dsimp only [Slot.val, Slot.loArg, Arg.val] at hc ⊢
      simp only [Bool.toNat_false, Nat.add_zero] at hc
      have hct : (BitVec.ofNat 64 c.toNat).toNat = c.toNat := by
        rw [BitVec.toNat_ofNat]; cases c <;> decide
      rw [hct]; change c.toNat * W64 + lo.toNat = ca.toNat + cb.toNat at hc; grind
    | w xb =>
      unfold emitAddD
      refine wp_addc_mk _ _ _ _ fun lo c hc => ?_
      refine hk (.d lo (BitVec.ofNat 64 c.toNat)) ?_ rfl
      dsimp only [Slot.val, Slot.loArg, Arg.val] at hc ⊢
      simp only [Bool.toNat_false, Nat.add_zero] at hc
      have hct : (BitVec.ofNat 64 c.toNat).toNat = c.toNat := by
        rw [BitVec.toNat_ofNat]; cases c <;> decide
      rw [hct]; change c.toNat * W64 + lo.toNat = ca.toNat + xb.toNat at hc; grind
  | w xa =>
    cases sb with
    | d lob hib =>
      unfold emitAddD
      refine wp_addc_mk _ _ _ _ fun lo c hc => ?_
      refine wp_addc_mk _ _ _ _ fun hi co hco => ?_
      refine hk (.d lo hi) ?_ rfl
      dsimp only [Slot.loArg, Arg.val] at hc hco
      simp only [Bool.toNat_false, Nat.add_zero, BitVec.toNat_ofNat] at hc hco
      have halg : co.toNat * W128 + (lo.toNat + W64 * hi.toNat) =
          xa.toNat + (lob.toNat + W64 * hib.toNat) := by
        rw [← hW128]
        have hc' : c.toNat * W64 + lo.toNat = lob.toNat + xa.toNat := hc
        have hco' : co.toNat * W64 + hi.toNat = hib.toNat + 0 + c.toNat := hco
        grind
      exact hdrop halg hfit
    | k cb =>
      unfold emitAddD
      refine wp_addc_mk _ _ _ _ fun lo c hc => ?_
      refine hk (.d lo (BitVec.ofNat 64 c.toNat)) ?_ rfl
      dsimp only [Slot.val, Slot.loArg, Arg.val] at hc ⊢
      simp only [Bool.toNat_false, Nat.add_zero] at hc
      have hct : (BitVec.ofNat 64 c.toNat).toNat = c.toNat := by
        rw [BitVec.toNat_ofNat]; cases c <;> decide
      rw [hct]; change c.toNat * W64 + lo.toNat = xa.toNat + cb.toNat at hc; grind
    | w xb =>
      unfold emitAddD
      refine wp_addc_mk _ _ _ _ fun lo c hc => ?_
      refine hk (.d lo (BitVec.ofNat 64 c.toNat)) ?_ rfl
      dsimp only [Slot.val, Slot.loArg, Arg.val] at hc ⊢
      simp only [Bool.toNat_false, Nat.add_zero] at hc
      have hct : (BitVec.ofNat 64 c.toNat).toNat = c.toNat := by
        rw [BitVec.toNat_ofNat]; cases c <;> decide
      rw [hct]; change c.toNat * W64 + lo.toNat = xa.toNat + xb.toNat at hc; grind

private theorem emitSubW_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {sa sb : Slot Val} {k : Slot Val → Expr Val Cont rs}
    (ha : sa.isDouble = false) (hb : sb.isDouble = false)
    (hle : sb.val ≤ sa.val)
    (hk : ∀ s : Slot Val, s.val = sa.val - sb.val → s.isDouble = false → wp Γ Q X (k s) m) :
    wp Γ Q X (emitSubW sa sb k) m := by
  have hsub : ∀ x y : BitVec 64, y.toNat ≤ x.toNat → (x - y).toNat = x.toNat - y.toNat := by
    intro x y h
    rw [BitVec.toNat_sub]
    have hx := x.isLt
    omega
  cases sa with
  | d _ _ => exact Bool.noConfusion ha
  | k ca =>
    cases sb with
    | d _ _ => exact Bool.noConfusion hb
    | k cb => exact hk (.k (ca - cb)) (hsub ca cb hle) rfl
    | w xb => exact hk (.w (ca - xb)) (hsub ca xb hle) rfl
  | w xa =>
    cases sb with
    | d _ _ => exact Bool.noConfusion hb
    | k cb => exact hk (.w (xa - cb)) (hsub xa cb hle) rfl
    | w xb => exact hk (.w (xa - xb)) (hsub xa xb hle) rfl

private theorem emitMulW_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {sa sb : Slot Val} {k : Slot Val → Expr Val Cont rs}
    (ha : sa.isDouble = false) (hb : sb.isDouble = false)
    (hfit : sa.val * sb.val < W64)
    (hk : ∀ s : Slot Val, s.val = sa.val * sb.val → s.isDouble = false → wp Γ Q X (k s) m) :
    wp Γ Q X (emitMulW sa sb k) m := by
  cases sa with
  | d _ _ => exact Bool.noConfusion ha
  | k ca =>
    cases sb with
    | d _ _ => exact Bool.noConfusion hb
    | k cb =>
      refine hk (.k (ca * cb)) ?_ rfl
      dsimp only [Slot.val] at hfit ⊢
      rw [BitVec.toNat_mul]
      exact Nat.mod_eq_of_lt hfit
    | w xb =>
      refine hk (.w (ca * xb)) ?_ rfl
      dsimp only [Slot.val] at hfit ⊢
      rw [BitVec.toNat_mul]
      exact Nat.mod_eq_of_lt hfit
  | w xa =>
    cases sb with
    | d _ _ => exact Bool.noConfusion hb
    | k cb =>
      refine hk (.w (xa * cb)) ?_ rfl
      dsimp only [Slot.val] at hfit ⊢
      rw [BitVec.toNat_mul]
      exact Nat.mod_eq_of_lt hfit
    | w xb =>
      refine hk (.w (xa * xb)) ?_ rfl
      dsimp only [Slot.val] at hfit ⊢
      rw [BitVec.toNat_mul]
      exact Nat.mod_eq_of_lt hfit

private theorem emitMulD_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {sa sb : Slot Val} {k : Slot Val → Expr Val Cont rs}
    (ha : sa.isDouble = false) (hb : sb.isDouble = false)
    (hk : ∀ s : Slot Val, s.val = sa.val * sb.val → s.isDouble = true → wp Γ Q X (k s) m) :
    wp Γ Q X (emitMulD sa sb k) m := by
  unfold emitMulD
  refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
  refine hk (.d lo hi) ?_ rfl
  rw [Slot.loArg_val_of_not_double ha, Slot.loArg_val_of_not_double hb] at hmul
  dsimp only [Slot.val, W64]
  rw [Nat.mul_comm, Nat.add_comm]
  exact hmul

private theorem emitShr_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {sa : Slot Val} {sh : Nat} {k : Slot Val → Expr Val Cont rs}
    (hfit : sa.val / 2 ^ sh < W64)
    (hk : ∀ s : Slot Val, s.val = sa.val / 2 ^ sh → s.isDouble = false → wp Γ Q X (k s) m) :
    wp Γ Q X (emitShr sa sh k) m := by
  cases sa with
  | k ca =>
    dsimp only [emitShr]
    by_cases h64 : sh < 64
    · rw [ite_eq_left h64]
      refine hk (.k (ca >>> sh)) ?_ rfl
      dsimp only [Slot.val]
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    · rw [ite_eq_right h64]
      refine hk (.k 0#64) ?_ rfl
      have hp : 2 ^ 64 ≤ 2 ^ sh := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt : ca.toNat < 2 ^ sh := Nat.lt_of_lt_of_le ca.isLt hp
      dsimp only [Slot.val]
      exact (Nat.div_eq_of_lt hlt).symm
  | w xa =>
    dsimp only [emitShr]
    by_cases h0 : sh = 0
    · subst h0
      exact hk (.w xa) (Nat.div_one _).symm rfl
    · rw [ite_eq_right (fun h => h0 (beq_iff_eq.mp h))]
      by_cases h64 : sh < 64
      · rw [ite_eq_left h64]
        refine hk (.w (xa >>> ((BitVec.ofNat 64 sh).toNat % 64))) ?_ rfl
        have hsh_lt : sh < 2 ^ 64 := by omega
        have hmod : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsh_lt, Nat.mod_eq_of_lt h64]
        dsimp only [Slot.val]
        rw [hmod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      · rw [ite_eq_right h64]
        refine hk (.k 0#64) ?_ rfl
        have hp : 2 ^ 64 ≤ 2 ^ sh := Nat.pow_le_pow_right (by decide) (by omega)
        have hlt : xa.toNat < 2 ^ sh := Nat.lt_of_lt_of_le xa.isLt hp
        dsimp only [Slot.val]
        exact (Nat.div_eq_of_lt hlt).symm
  | d lo hi =>
    dsimp only [emitShr]
    by_cases h0 : sh = 0
    · subst h0
      dsimp only [Slot.val] at hfit
      rw [Nat.pow_zero, Nat.div_one] at hfit
      have hhi0 : hi.toNat = 0 := by
        cases h : hi.toNat with
        | zero => rfl
        | succ _ =>
          have : W64 ≤ W64 * hi.toNat := by
            rw [h]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          omega
      refine hk (.w lo) ?_ rfl
      dsimp only [Slot.val]
      rw [Nat.pow_zero, Nat.div_one, hhi0, Nat.mul_zero, Nat.add_zero]
    · rw [ite_eq_right (fun h => h0 (beq_iff_eq.mp h))]
      by_cases h64 : sh < 64
      · rw [ite_eq_left h64]
        refine hk (.w _) ?_ rfl
        exact bv_fshr64_toNat hi lo h64 hfit
      · rw [ite_eq_right h64]
        by_cases heq64 : sh = 64
        · subst heq64
          refine hk (.w hi) ?_ rfl
          dsimp only [Slot.val, W64]
          rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt lo.isLt,
            Nat.zero_add]
        · rw [ite_eq_right (fun h => heq64 (beq_iff_eq.mp h))]
          by_cases h128 : sh < 128
          · rw [ite_eq_left h128]
            refine hk (.w (hi >>> ((BitVec.ofNat 64 (sh - 64)).toNat % 64))) ?_ rfl
            have hsh' : sh - 64 < 64 := by omega
            have hsh'_lt : sh - 64 < 2 ^ 64 := by omega
            have hmod : (BitVec.ofNat 64 (sh - 64)).toNat % 64 = sh - 64 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsh'_lt, Nat.mod_eq_of_lt hsh']
            dsimp only [Slot.val, W64]
            rw [hmod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
            have hpow : 2 ^ sh = 2 ^ 64 * 2 ^ (sh - 64) := by
              rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
            rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ 64),
              Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt lo.isLt, Nat.zero_add]
          · rw [ite_eq_right h128]
            refine hk (.k 0#64) ?_ rfl
            have hv : lo.toNat + W64 * hi.toNat < W128 := by
              have hlo := lo.isLt; have hhi := hi.isLt
              change lo.toNat < W64 at hlo; change hi.toNat < W64 at hhi
              have h1 : hi.toNat ≤ W64 - 1 := Nat.le_sub_one_of_lt hhi
              have h2 : W64 * hi.toNat ≤ W64 * (W64 - 1) := Nat.mul_le_mul_left _ h1
              have h3 : W64 + W64 * (W64 - 1) = W128 := by decide
              omega
            have hp : W128 ≤ 2 ^ sh := Nat.pow_le_pow_right (by decide) (by omega)
            have hlt : lo.toNat + W64 * hi.toNat < 2 ^ sh := Nat.lt_of_lt_of_le hv hp
            dsimp only [Slot.val]
            exact (Nat.div_eq_of_lt hlt).symm

private theorem emitLow_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {sa : Slot Val} {sh : Nat} {k : Slot Val → Expr Val Cont rs}
    (hsh : sh ≤ 64)
    (hk : ∀ s : Slot Val, s.val = sa.val % 2 ^ sh → s.isDouble = false → wp Γ Q X (k s) m) :
    wp Γ Q X (emitLow sa sh k) m := by
  by_cases h0 : sh = 0
  · subst h0
    dsimp only [emitLow]
    exact hk (.k 0#64) (by rw [Nat.pow_zero, Nat.mod_one]; rfl) rfl
  · by_cases h64 : sh = 64
    · subst h64
      cases sa with
      | k ca => exact hk (.k ca) (Nat.mod_eq_of_lt ca.isLt).symm rfl
      | w xa => exact hk (.w xa) (Nat.mod_eq_of_lt xa.isLt).symm rfl
      | d lo hi =>
        refine hk (.w lo) ?_ rfl
        dsimp only [Slot.val, W64]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo.isLt]
    · have hlt64 : sh < 64 := by omega
      have hb0 : (sh == 0) = false := beq_eq_false_iff_ne.mpr h0
      have hb64 : (sh == 64) = false := beq_eq_false_iff_ne.mpr h64
      cases sa with
      | k ca =>
        dsimp only [emitLow]; rw [hb0, hb64]
        exact hk (.k (ca &&& BitVec.ofNat 64 (2 ^ sh - 1))) (bv_and_mask_toNat ca hlt64) rfl
      | w xa =>
        dsimp only [emitLow]; rw [hb0, hb64]
        exact hk (.w (xa &&& BitVec.ofNat 64 (2 ^ sh - 1))) (bv_and_mask_toNat xa hlt64) rfl
      | d lo hi =>
        dsimp only [emitLow]; rw [hb0, hb64]
        refine hk (.w (lo &&& BitVec.ofNat 64 (2 ^ sh - 1))) ?_ rfl
        dsimp only [Slot.val, W64]
        rw [bv_and_mask_toNat lo hlt64]
        have hdvd : 2 ^ sh ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-! ## 3. Main Lowering Soundness Theorems -/

private theorem lowerRecK_add_emit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {B : Nat → Nat × Nat} {ρ : Nat → Nat}
    {a b : E} {la ha' lb hb' : Nat} {x y : Slot Val} {cache2 : Cache Val}
    {k : (Nat × Nat) → Slot Val → Cache Val → Expr Val Cont rs}
    (ha : a.rng B = some (la, ha')) (hb : b.rng B = some (lb, hb'))
    (h128 : ha' + hb' < W128)
    (hval : (x.val : Int) + (y.val : Int) = (E.add a b).eval ρ)
    (hle : x.val + y.val ≤ ha' + hb')
    (hx_nd : ¬ W64 ≤ ha' + hb' → x.isDouble = false)
    (hy_nd : ¬ W64 ≤ ha' + hb' → y.isDouble = false)
    (hc2 : CacheOk B ρ cache2)
    (hk : ∀ s cache', (s.val : Int) = (E.add a b).eval ρ →
      s.isDouble = decide (W64 ≤ ha' + hb') →
      CacheOk B ρ cache' → wp Γ Q X (k (la + lb, ha' + hb') s cache') m) :
    wp Γ Q X (if W64 ≤ ha' + hb' then
      emitAddD x y fun s =>
        k (la + lb, ha' + hb') s ((.add a b, (la + lb, ha' + hb'), s) :: cache2)
    else
      emitAddW x y fun s =>
        k (la + lb, ha' + hb') s ((.add a b, (la + lb, ha' + hb'), s) :: cache2)) m := by
  have hr_full : (E.add a b).rng B = some (la + lb, ha' + hb') := by
    dsimp only [E.rng]; rw [ha, hb]; exact ite_eq_left h128
  have hsum_lt : x.val + y.val < W128 := Nat.lt_of_le_of_lt hle h128
  by_cases hw : W64 ≤ ha' + hb'
  · rw [ite_eq_left hw]
    refine emitAddD_spec hsum_lt fun s hs hdbl => ?_
    have hve : (s.val : Int) = (E.add a b).eval ρ := by omega
    have hde : s.isDouble = decide (W64 ≤ ha' + hb') := by rw [hdbl, decide_eq_true hw]
    refine hk s _ hve hde fun e0 r0 s0 hmem => ?_
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead; exact ⟨hr_full, hve, hde⟩
    · exact hc2 e0 r0 s0 htail
  · rw [ite_eq_right hw]
    refine emitAddW_spec (hx_nd hw) (hy_nd hw) (by omega) fun s hs hdbl => ?_
    have hve : (s.val : Int) = (E.add a b).eval ρ := by omega
    have hde : s.isDouble = decide (W64 ≤ ha' + hb') := by rw [hdbl, decide_eq_false hw]
    refine hk s _ hve hde fun e0 r0 s0 hmem => ?_
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead; exact ⟨hr_full, hve, hde⟩
    · exact hc2 e0 r0 s0 htail

private theorem lowerRecK_mul_emit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {B : Nat → Nat × Nat} {ρ : Nat → Nat}
    {a b : E} {la ha' lb hb' : Nat} {x y : Slot Val} {cache2 : Cache Val}
    {k : (Nat × Nat) → Slot Val → Cache Val → Expr Val Cont rs}
    (ha : a.rng B = some (la, ha')) (hb : b.rng B = some (lb, hb'))
    (hc : ha' < W64 ∧ hb' < W64)
    (hx_nd : x.isDouble = false) (hy_nd : y.isDouble = false)
    (hval : (x.val : Int) * (y.val : Int) = (E.mul a b).eval ρ)
    (hle : x.val * y.val ≤ ha' * hb')
    (hc2 : CacheOk B ρ cache2)
    (hk : ∀ s cache', (s.val : Int) = (E.mul a b).eval ρ →
      s.isDouble = decide (W64 ≤ ha' * hb') →
      CacheOk B ρ cache' → wp Γ Q X (k (la * lb, ha' * hb') s cache') m) :
    wp Γ Q X (if W64 ≤ ha' * hb' then
      emitMulD x y fun s =>
        k (la * lb, ha' * hb') s ((.mul a b, (la * lb, ha' * hb'), s) :: cache2)
    else
      emitMulW x y fun s =>
        k (la * lb, ha' * hb') s ((.mul a b, (la * lb, ha' * hb'), s) :: cache2)) m := by
  have hr_full : (E.mul a b).rng B = some (la * lb, ha' * hb') := by
    dsimp only [E.rng]; rw [ha, hb]; exact ite_eq_left hc
  by_cases hw : W64 ≤ ha' * hb'
  · rw [ite_eq_left hw]
    refine emitMulD_spec hx_nd hy_nd fun s hs hdbl => ?_
    have hve : (s.val : Int) = (E.mul a b).eval ρ := by
      rw [hs]; push_cast; exact hval
    have hde : s.isDouble = decide (W64 ≤ ha' * hb') := by rw [hdbl, decide_eq_true hw]
    refine hk s _ hve hde fun e0 r0 s0 hmem => ?_
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead; exact ⟨hr_full, hve, hde⟩
    · exact hc2 e0 r0 s0 htail
  · rw [ite_eq_right hw]
    refine emitMulW_spec hx_nd hy_nd (by omega) fun s hs hdbl => ?_
    have hve : (s.val : Int) = (E.mul a b).eval ρ := by
      rw [hs]; push_cast; exact hval
    have hde : s.isDouble = decide (W64 ≤ ha' * hb') := by rw [hdbl, decide_eq_false hw]
    refine hk s _ hve hde fun e0 r0 s0 hmem => ?_
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead; exact ⟨hr_full, hve, hde⟩
    · exact hc2 e0 r0 s0 htail

/-- Core induction proving `lowerRecK` sound for arbitrary `swapPred` and `reload`. -/
public theorem lowerRecK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {B : Nat → Nat × Nat} {ins : List (BitVec 64 × Nat)} {ρ : Nat → Nat}
    {swapPred : E → Bool} {reload : Bool} {e : E} {r : Nat × Nat} {cache : Cache Val}
    {k : (Nat × Nat) → Slot Val → Cache Val → Expr Val Cont rs}
    (hB : ∀ i, (B i).1 ≤ ρ i ∧ ρ i ≤ (B i).2)
    (hr : e.rng B = some r)
    (hin : InputsAt B ins ρ m)
    (hcache : CacheOk B ρ cache)
    (hk : ∀ s cache', (s.val : Int) = e.eval ρ → s.isDouble = decide (W64 ≤ r.2) →
      CacheOk B ρ cache' → wp Γ Q X (k r s cache') m) :
    wp Γ Q X (lowerRecK B ins swapPred reload e cache k) m := by
  induction e generalizing r cache k with
  | var i =>
    dsimp only [E.rng] at hr
    by_cases hc : (B i).1 ≤ (B i).2 ∧ (B i).2 < W64
    · rw [ite_eq_left hc] at hr
      cases hr
      have hbi := hB i
      have hlt64 : ρ i < W64 := Nat.lt_of_le_of_lt hbi.2 hc.2
      obtain ⟨p, off, hget, hload⟩ := hin i hc.1 hc.2
      have hnotw : decide (W64 ≤ (B i).2) = false := decide_eq_false (by omega)
      have hval : ((Slot.w (BitVec.ofNat 64 (ρ i))).val : Int) = (E.var i).eval ρ := by
        dsimp only [Slot.val, E.eval]
        rw [BitVec.toNat_ofNat]
        exact_mod_cast Nat.mod_eq_of_lt hlt64
      cases reload with
      | false =>
        dsimp only [lowerRecK]
        cases hlu : Cache.lookup cache (.var i) with
        | some prs =>
          rcases prs with ⟨r', s⟩
          obtain ⟨hr', hval', hdbl⟩ := hcache _ _ _ (Cache.lookup_mem hlu)
          dsimp only [E.rng] at hr'
          rw [ite_eq_left hc] at hr'
          injection hr' with hr'
          subst hr'
          exact hk s cache hval' hdbl hcache
        | none =>
          rw [hget]
          refine emitLoadLimb_spec hload ?_
          refine hk (.w (BitVec.ofNat 64 (ρ i)))
            ((.var i, B i, .w (BitVec.ofNat 64 (ρ i))) :: cache)
            hval hnotw.symm ?_
          intro e0 r0 s0 hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            exact ⟨by dsimp only [E.rng]; exact ite_eq_left hc, hval, hnotw.symm⟩
          · exact hcache e0 r0 s0 htail
      | true =>
        dsimp only [lowerRecK]
        rw [hget]
        refine emitLoadLimb_spec hload ?_
        exact hk (.w (BitVec.ofNat 64 (ρ i))) cache hval hnotw.symm hcache
    · rw [ite_eq_right hc] at hr; cases hr
  | const c =>
    dsimp only [E.rng] at hr
    by_cases hc : c < W64
    · rw [ite_eq_left hc] at hr
      cases hr
      dsimp only [lowerRecK]
      have hval : ((Slot.k (BitVec.ofNat 64 c)).val : Int) = (E.const c).eval ρ := by
        dsimp only [Slot.val, E.eval]
        rw [BitVec.toNat_ofNat]
        exact_mod_cast Nat.mod_eq_of_lt hc
      exact hk (.k (BitVec.ofNat 64 c)) cache hval
        (decide_eq_false (by omega : ¬ W64 ≤ c)).symm hcache
    · rw [ite_eq_right hc] at hr; cases hr
  | add a b iha ihb =>
    dsimp only [E.rng] at hr
    cases ha : a.rng B with
    | none => rw [ha] at hr; cases hr
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      cases hb : b.rng B with
      | none => rw [ha, hb] at hr; cases hr
      | some pb =>
        rcases pb with ⟨lb, hb'⟩
        rw [ha, hb] at hr
        dsimp only at hr
        by_cases h128 : ha' + hb' < W128
        · rw [ite_eq_left h128] at hr
          cases hr
          have hr_full : (E.add a b).rng B = some (la + lb, ha' + hb') := by
            dsimp only [E.rng]; rw [ha, hb]; exact ite_eq_left h128
          have hsa := E.rng_sound hB ha
          have hsb := E.rng_sound hB hb
          dsimp only [lowerRecK]
          cases hlu : Cache.lookup cache (.add a b) with
          | some prs =>
            rcases prs with ⟨r', s⟩
            obtain ⟨hr', hval, hdbl⟩ := hcache _ _ _ (Cache.lookup_mem hlu)
            rw [hr_full] at hr'
            injection hr' with hr'
            subst hr'
            exact hk s cache hval hdbl hcache
          | none =>
            cases swapPred (.add a b)
            · dsimp only
              refine iha ha hcache fun sa cache1 hva hda hc1 => ?_
              refine ihb hb hc1 fun sb cache2 hvb hdb hc2 => ?_
              exact lowerRecK_add_emit ha hb h128
                (by dsimp only [E.eval]; rw [hva, hvb]) (by omega)
                (fun hw => by rw [hda]; exact decide_eq_false (by omega))
                (fun hw => by rw [hdb]; exact decide_eq_false (by omega)) hc2 hk
            · dsimp only
              refine ihb hb hcache fun sb cache1 hvb hdb hc1 => ?_
              refine iha ha hc1 fun sa cache2 hva hda hc2 => ?_
              exact lowerRecK_add_emit ha hb h128
                (by dsimp only [E.eval]; rw [hva, hvb, Int.add_comm]) (by omega)
                (fun hw => by rw [hdb]; exact decide_eq_false (by omega))
                (fun hw => by rw [hda]; exact decide_eq_false (by omega)) hc2 hk
        · rw [ite_eq_right h128] at hr; cases hr
  | sub a b iha ihb =>
    dsimp only [E.rng] at hr
    cases ha : a.rng B with
    | none => rw [ha] at hr; cases hr
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      cases hb : b.rng B with
      | none => rw [ha, hb] at hr; cases hr
      | some pb =>
        rcases pb with ⟨lb, hb'⟩
        rw [ha, hb] at hr
        dsimp only at hr
        by_cases hc : hb' ≤ la ∧ ha' < W64 ∧ hb' < W64
        · rw [ite_eq_left hc] at hr
          cases hr
          have hr_full : (E.sub a b).rng B = some (la - hb', ha' - lb) := by
            dsimp only [E.rng]; rw [ha, hb]; exact ite_eq_left hc
          have hsa := E.rng_sound hB ha
          have hsb := E.rng_sound hB hb
          dsimp only [lowerRecK]
          cases hlu : Cache.lookup cache (.sub a b) with
          | some prs =>
            rcases prs with ⟨r', s⟩
            obtain ⟨hr', hval, hdbl⟩ := hcache _ _ _ (Cache.lookup_mem hlu)
            rw [hr_full] at hr'
            injection hr' with hr'
            subst hr'
            exact hk s cache hval hdbl hcache
          | none =>
            refine iha ha hcache fun sa cache1 hva hda hc1 => ?_
            refine ihb hb hc1 fun sb cache2 hvb hdb hc2 => ?_
            have hda' : sa.isDouble = false := by rw [hda]; exact decide_eq_false (by omega)
            have hdb' : sb.isDouble = false := by rw [hdb]; exact decide_eq_false (by omega)
            have hle : sb.val ≤ sa.val := by omega
            refine emitSubW_spec hda' hdb' hle fun s hs hdbl => ?_
            have hve : (s.val : Int) = (E.sub a b).eval ρ := by
              dsimp only [E.eval]; omega
            have hde : s.isDouble = decide (W64 ≤ ha' - lb) := by
              rw [hdbl, decide_eq_false (by omega)]
            refine hk s _ hve hde fun e0 r0 s0 hmem => ?_
            rcases List.mem_cons.mp hmem with hhead | htail
            · cases hhead; exact ⟨hr_full, hve, hde⟩
            · exact hc2 e0 r0 s0 htail
        · rw [ite_eq_right hc] at hr; cases hr
  | mul a b iha ihb =>
    dsimp only [E.rng] at hr
    cases ha : a.rng B with
    | none => rw [ha] at hr; cases hr
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      cases hb : b.rng B with
      | none => rw [ha, hb] at hr; cases hr
      | some pb =>
        rcases pb with ⟨lb, hb'⟩
        rw [ha, hb] at hr
        dsimp only at hr
        by_cases hc : ha' < W64 ∧ hb' < W64
        · rw [ite_eq_left hc] at hr
          cases hr
          have hr_full : (E.mul a b).rng B = some (la * lb, ha' * hb') := by
            dsimp only [E.rng]; rw [ha, hb]; exact ite_eq_left hc
          have hsa := E.rng_sound hB ha
          have hsb := E.rng_sound hB hb
          dsimp only [lowerRecK]
          cases hlu : Cache.lookup cache (.mul a b) with
          | some prs =>
            rcases prs with ⟨r', s⟩
            obtain ⟨hr', hval, hdbl⟩ := hcache _ _ _ (Cache.lookup_mem hlu)
            rw [hr_full] at hr'
            injection hr' with hr'
            subst hr'
            exact hk s cache hval hdbl hcache
          | none =>
            cases swapPred (.mul a b)
            · dsimp only
              refine iha ha hcache fun sa cache1 hva hda hc1 => ?_
              refine ihb hb hc1 fun sb cache2 hvb hdb hc2 => ?_
              exact lowerRecK_mul_emit ha hb hc
                (by rw [hda]; exact decide_eq_false (by omega))
                (by rw [hdb]; exact decide_eq_false (by omega))
                (by dsimp only [E.eval]; rw [hva, hvb])
                (Nat.mul_le_mul (by omega) (by omega)) hc2 hk
            · dsimp only
              refine ihb hb hcache fun sb cache1 hvb hdb hc1 => ?_
              refine iha ha hc1 fun sa cache2 hva hda hc2 => ?_
              exact lowerRecK_mul_emit ha hb hc
                (by rw [hdb]; exact decide_eq_false (by omega))
                (by rw [hda]; exact decide_eq_false (by omega))
                (by dsimp only [E.eval]; rw [hva, hvb, Int.mul_comm])
                (Nat.mul_comm sb.val sa.val ▸ Nat.mul_le_mul (by omega) (by omega)) hc2 hk
        · rw [ite_eq_right hc] at hr; cases hr
  | shr a sh iha =>
    dsimp only [E.rng] at hr
    cases ha : a.rng B with
    | none => rw [ha] at hr; cases hr
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      rw [ha] at hr
      dsimp only at hr
      by_cases hq : ha' / 2 ^ sh < W64
      · rw [ite_eq_left hq] at hr
        cases hr
        have hr_full : (E.shr a sh).rng B = some (la / 2 ^ sh, ha' / 2 ^ sh) := by
          dsimp only [E.rng]; rw [ha]; exact ite_eq_left hq
        have hsa := E.rng_sound hB ha
        dsimp only [lowerRecK]
        cases hlu : Cache.lookup cache (.shr a sh) with
        | some prs =>
          rcases prs with ⟨r', s⟩
          obtain ⟨hr', hval, hdbl⟩ := hcache _ _ _ (Cache.lookup_mem hlu)
          rw [hr_full] at hr'
          injection hr' with hr'
          subst hr'
          exact hk s cache hval hdbl hcache
        | none =>
          refine iha ha hcache fun sa cache1 hva _ hc1 => ?_
          have hdiv_le : sa.val / 2 ^ sh ≤ ha' / 2 ^ sh := Nat.div_le_div_right (by omega)
          refine emitShr_spec (Nat.lt_of_le_of_lt hdiv_le hq) fun s hs hdbl => ?_
          have hve : (s.val : Int) = (E.shr a sh).eval ρ := by
            dsimp only [E.eval]; rw [hs, Int.natCast_ediv, hva]
          have hde : s.isDouble = decide (W64 ≤ ha' / 2 ^ sh) := by
            rw [hdbl, decide_eq_false (by omega)]
          refine hk s _ hve hde fun e0 r0 s0 hmem => ?_
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead; exact ⟨hr_full, hve, hde⟩
          · exact hc1 e0 r0 s0 htail
      · rw [ite_eq_right hq] at hr; cases hr
  | low a sh iha =>
    dsimp only [E.rng] at hr
    cases ha : a.rng B with
    | none => rw [ha] at hr; cases hr
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      rw [ha] at hr
      dsimp only at hr
      by_cases hsh : sh ≤ 64
      · rw [ite_eq_left hsh] at hr
        have hm_lt : 2 ^ sh - 1 < W64 := by
          have hp : 2 ^ sh ≤ W64 := Nat.pow_le_pow_right (by decide) hsh
          have hpos : 0 < 2 ^ sh := Nat.pow_pos (by decide)
          omega
        have hr_eq : r = if ha' ≤ 2 ^ sh - 1 then (la, ha') else (0, 2 ^ sh - 1) := by
          by_cases hle : ha' ≤ 2 ^ sh - 1
          · rw [ite_eq_left hle] at hr ⊢; injection hr with hr; exact hr.symm
          · rw [ite_eq_right hle] at hr ⊢; injection hr with hr; exact hr.symm
        have hr2_lt : r.2 < W64 := by
          by_cases hle : ha' ≤ 2 ^ sh - 1
          · rw [hr_eq, ite_eq_left hle]; omega
          · rw [hr_eq, ite_eq_right hle]; exact hm_lt
        have hr_full : (E.low a sh).rng B = some r := by
          dsimp only [E.rng]; rw [ha]; dsimp only; rw [ite_eq_left hsh, hr_eq]
          by_cases hle : ha' ≤ 2 ^ sh - 1
          · rw [ite_eq_left hle, ite_eq_left hle]
          · rw [ite_eq_right hle, ite_eq_right hle]
        dsimp only [lowerRecK]
        cases hlu : Cache.lookup cache (.low a sh) with
        | some prs =>
          rcases prs with ⟨r', s⟩
          obtain ⟨hr', hval, hdbl⟩ := hcache _ _ _ (Cache.lookup_mem hlu)
          rw [hr_full] at hr'
          injection hr' with hr'
          subst hr'
          exact hk s cache hval hdbl hcache
        | none =>
          refine iha ha hcache fun sa cache1 hva _ hc1 => ?_
          refine emitLow_spec hsh fun s hs hdbl => ?_
          have hve : (s.val : Int) = (E.low a sh).eval ρ := by
            dsimp only [E.eval]; rw [hs, Int.natCast_emod, hva]
          have hde : s.isDouble = decide (W64 ≤ r.2) := by
            rw [hdbl, decide_eq_false (by omega)]
          rw [← hr_eq]
          refine hk s _ hve hde fun e0 r0 s0 hmem => ?_
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead; exact ⟨hr_full, hve, hde⟩
          · exact hc1 e0 r0 s0 htail
      · rw [ite_eq_right hsh] at hr; cases hr

/-- Soundness of `lowerCoreK` for any swap predicate and reload flag. -/
public theorem lowerCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {B : Nat → Nat × Nat} {ins : List (BitVec 64 × Nat)} {ρ : Nat → Nat}
    {swapPred : E → Bool} {reload : Bool} {e : E} {cache : Cache Val}
    {k : Slot Val → Cache Val → Expr Val Cont rs}
    (hB : ∀ i, (B i).1 ≤ ρ i ∧ ρ i ≤ (B i).2)
    (hc : e.check B = true)
    (hin : InputsAt B ins ρ m)
    (hcache : CacheOk B ρ cache)
    (hk : ∀ s cache', (s.val : Int) = e.eval ρ → CacheOk B ρ cache' → wp Γ Q X (k s cache') m) :
    wp Γ Q X (lowerCoreK B ins swapPred reload e cache k) m := by
  unfold E.check at hc
  cases hr : e.rng B with
  | none => rw [hr] at hc; cases hc
  | some r =>
    exact lowerRecK_spec hB hr hin hcache fun s cache' hval _ hc' => hk s cache' hval hc'

/-- Normative soundness theorem for default `lowerK`. -/
public theorem lowerK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {B : Nat → Nat × Nat} {ins : List (BitVec 64 × Nat)} {ρ : Nat → Nat}
    {e : E} {cache : Cache Val} {k : Slot Val → Cache Val → Expr Val Cont rs}
    (hB : ∀ i, (B i).1 ≤ ρ i ∧ ρ i ≤ (B i).2)
    (hc : e.check B = true)
    (hin : InputsAt B ins ρ m)
    (hcache : CacheOk B ρ cache)
    (hk : ∀ s cache', (s.val : Int) = e.eval ρ → CacheOk B ρ cache' → wp Γ Q X (k s cache') m) :
    wp Γ Q X (lowerK B ins e cache k) m :=
  lowerCoreK_spec hB hc hin hcache hk

/-- Pre-lowering any list of subterms preserves `CacheOk` and memory `m`. -/
public theorem preLowerK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {B : Nat → Nat × Nat} {ins : List (BitVec 64 × Nat)} {ρ : Nat → Nat}
    {swapPred : E → Bool} {reload : Bool} {pre : List E} {cache : Cache Val}
    {k : Cache Val → Expr Val Cont rs}
    (hB : ∀ i, (B i).1 ≤ ρ i ∧ ρ i ≤ (B i).2)
    (hin : InputsAt B ins ρ m)
    (hcache : CacheOk B ρ cache)
    (hk : ∀ cache', CacheOk B ρ cache' → wp Γ Q X (k cache') m) :
    wp Γ Q X (preLowerK B ins swapPred reload pre cache k) m := by
  induction pre generalizing cache with
  | nil => exact hk cache hcache
  | cons e rest ih =>
    dsimp only [preLowerK]
    cases hc : e.check B
    · exact ih hcache
    · exact lowerCoreK_spec hB hc hin hcache fun _ cache1 _ hc1 => ih hc1

/-- Normative soundness for `lowerSchedK` (holds for any untrusted `order`, `swap`, `reload`). -/
public theorem lowerSchedK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {B : Nat → Nat × Nat} {ins : List (BitVec 64 × Nat)} {ρ : Nat → Nat}
    (order swap : List Nat) (reload : Bool)
    {e : E} {cache : Cache Val} {k : Slot Val → Cache Val → Expr Val Cont rs}
    (hB : ∀ i, (B i).1 ≤ ρ i ∧ ρ i ≤ (B i).2)
    (hc : e.check B = true)
    (hin : InputsAt B ins ρ m)
    (hcache : CacheOk B ρ cache)
    (hk : ∀ s cache', (s.val : Int) = e.eval ρ → CacheOk B ρ cache' → wp Γ Q X (k s cache') m) :
    wp Γ Q X (lowerSchedK B ins order swap reload e cache k) m := by
  unfold lowerSchedK
  exact preLowerK_spec hB hin hcache fun cache1 hc1 =>
    lowerCoreK_spec hB hc hin hc1 hk

/-- Soundness of `lowerListK` returning single-word slots when every output fits in `< 2^64`. -/
public theorem lowerListK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {B : Nat → Nat × Nat} {ins : List (BitVec 64 × Nat)} {ρ : Nat → Nat}
    {swapPred : E → Bool} {reload : Bool} {es : List E} {cache : Cache Val}
    {k : List (Slot Val) → Cache Val → Expr Val Cont rs}
    (hB : ∀ i, (B i).1 ≤ ρ i ∧ ρ i ≤ (B i).2)
    (hcs : ∀ e ∈ es, ∃ lo hi, e.rng B = some (lo, hi) ∧ hi < W64)
    (hin : InputsAt B ins ρ m)
    (hcache : CacheOk B ρ cache)
    (hk : ∀ ss cache' (hlen : ss.length = es.length),
      (∀ (i : Nat) (hi : i < es.length),
        let s := ss[i]'(hlen ▸ hi)
        s.isDouble = false ∧ (s.val : Int) = es[i].eval ρ ∧
          (s.loArg.val.toNat : Int) = es[i].eval ρ) →
      CacheOk B ρ cache' → wp Γ Q X (k ss cache') m) :
    wp Γ Q X (lowerListK B ins swapPred reload es cache k) m := by
  induction es generalizing cache k with
  | nil =>
    exact hk [] cache rfl (fun i hi => nomatch hi) hcache
  | cons e rest ih =>
    obtain ⟨lo, hi, hr, hlt⟩ := hcs e (List.Mem.head rest)
    have hrest : ∀ e' ∈ rest, ∃ lo hi, e'.rng B = some (lo, hi) ∧ hi < W64 :=
      fun e' he' => hcs e' (List.Mem.tail e he')
    dsimp only [lowerListK, lowerCoreK]
    refine lowerRecK_spec hB hr hin hcache fun s cache1 hval hdbl hc1 => ?_
    have hnd : s.isDouble = false := by rw [hdbl]; exact decide_eq_false (by omega)
    have hlo : (s.loArg.val.toNat : Int) = e.eval ρ := by
      rw [Slot.loArg_val_of_not_double hnd]; exact hval
    refine ih hrest hc1 fun ss cache2 hlen hss hc2 => ?_
    refine hk (s :: ss) cache2 (by simp [hlen]) ?_ hc2
    intro i hi
    cases i with
    | zero => exact ⟨hnd, hval, hlo⟩
    | succ i => exact hss i (by simp at hi; omega)

/-- Soundness of `lowerListSchedK` for any untrusted `order`, `swap`, `reload`. -/
public theorem lowerListSchedK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {B : Nat → Nat × Nat} {ins : List (BitVec 64 × Nat)} {ρ : Nat → Nat}
    (order swap : List Nat) (reload : Bool)
    {es : List E} {cache : Cache Val} {k : List (Slot Val) → Cache Val → Expr Val Cont rs}
    (hB : ∀ i, (B i).1 ≤ ρ i ∧ ρ i ≤ (B i).2)
    (hcs : ∀ e ∈ es, ∃ lo hi, e.rng B = some (lo, hi) ∧ hi < W64)
    (hin : InputsAt B ins ρ m)
    (hcache : CacheOk B ρ cache)
    (hk : ∀ ss cache' (hlen : ss.length = es.length),
      (∀ (i : Nat) (hi : i < es.length),
        let s := ss[i]'(hlen ▸ hi)
        s.isDouble = false ∧ (s.val : Int) = es[i].eval ρ ∧
          (s.loArg.val.toNat : Int) = es[i].eval ρ) →
      CacheOk B ρ cache' → wp Γ Q X (k ss cache') m) :
    wp Γ Q X (lowerListSchedK B ins order swap reload es cache k) m := by
  unfold lowerListSchedK
  exact preLowerK_spec hB hin hcache fun cache1 hc1 =>
    lowerListK_spec hB hcs hin hc1 hk

/-! ## 4. Parametric PHOAS Well-Formedness (`Wf`) for `lowerK` / `lowerListK` / `lowerListSchedK` -/

/-- Relational equivalence between two `Slot`s under PHOAS context `G`. -/
@[expose] public def SlotRel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) : Slot V₁ → Slot V₂ → Prop
  | .k c₁, .k c₂ => c₁ = c₂
  | .w x₁, .w x₂ => ⟨i64, x₁, x₂⟩ ∈ G
  | .d lo₁ hi₁, .d lo₂ hi₂ => ⟨i64, lo₁, lo₂⟩ ∈ G ∧ ⟨i64, hi₁, hi₂⟩ ∈ G
  | _, _ => False

/-- Relational equivalence between two lowering caches under `G`. -/
public inductive CacheRel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    Cache V₁ → Cache V₂ → Prop
  | nil : CacheRel G [] []
  | cons {e r s₁ s₂ c₁ c₂} : SlotRel G s₁ s₂ → CacheRel G c₁ c₂ →
      CacheRel G ((e, r, s₁) :: c₁) ((e, r, s₂) :: c₂)

/-- Relational equivalence between two input pointer-offset tables under `G`. -/
@[expose] public def InsRel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂)
    (ins₁ : List (V₁ i64 × Nat)) (ins₂ : List (V₂ i64 × Nat)) : Prop :=
  ins₁.length = ins₂.length ∧
  ∀ (i : Nat), match ins₁[i]?, ins₂[i]? with
    | none, none => True
    | some (p₁, o₁), some (p₂, o₂) => o₁ = o₂ ∧ ⟨i64, p₁, p₂⟩ ∈ G
    | _, _ => False

/-- Relational equivalence between two slot lists under `G`. -/
public inductive SlotListRel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    List (Slot V₁) → List (Slot V₂) → Prop
  | nil : SlotListRel G [] []
  | cons {s₁ s₂ r₁ r₂} : SlotRel G s₁ s₂ → SlotListRel G r₁ r₂ →
      SlotListRel G (s₁ :: r₁) (s₂ :: r₂)

private theorem slotRel_mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    {s₁ : Slot V₁} {s₂ : Slot V₂} (hsub : ∀ x ∈ G, x ∈ G') (h : SlotRel G s₁ s₂) :
    SlotRel G' s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> try exact False.elim h
  · exact h
  · exact hsub _ h
  · exact ⟨hsub _ h.1, hsub _ h.2⟩

private theorem slotRel_loArg {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    {s₁ : Slot V₁} {s₂ : Slot V₂} (h : SlotRel G s₁ s₂) :
    ArgRel G i64 s₁.loArg s₂.loArg := by
  cases s₁ <;> cases s₂ <;> try exact False.elim h
  · subst h; exact .imm _
  · exact .var h
  · exact .var h.1

public theorem slotListRel_loArg {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    {ss₁ : List (Slot V₁)} {ss₂ : List (Slot V₂)} (h : SlotListRel G ss₁ ss₂) :
    ∀ {P : List (Arg V₁ i64) → List (Arg V₂ i64) → Prop},
      P [] [] →
      (∀ {a₁ a₂ r₁ r₂}, ArgRel G i64 a₁ a₂ → P r₁ r₂ → P (a₁ :: r₁) (a₂ :: r₂)) →
      P (ss₁.map Slot.loArg) (ss₂.map Slot.loArg) := by
  intro P hnil hcons
  induction h with
  | nil => exact hnil
  | cons hs _ ih => exact hcons (slotRel_loArg hs) ih

private theorem cacheRel_mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    {c₁ : Cache V₁} {c₂ : Cache V₂} (hsub : ∀ x ∈ G, x ∈ G') (h : CacheRel G c₁ c₂) :
    CacheRel G' c₁ c₂ := by
  induction h with
  | nil => exact .nil
  | cons hs _ ih => exact .cons (slotRel_mono hsub hs) ih

private theorem insRel_mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    {ins₁ : List (V₁ i64 × Nat)} {ins₂ : List (V₂ i64 × Nat)}
    (hsub : ∀ x ∈ G, x ∈ G') (h : InsRel G ins₁ ins₂) : InsRel G' ins₁ ins₂ := by
  refine ⟨h.1, fun i => ?_⟩
  have hi := h.2 i
  cases h1 : ins₁[i]? with
  | none =>
    cases h2 : ins₂[i]? with
    | none => trivial
    | some _ => rw [h1, h2] at hi; exact hi
  | some p1 =>
    cases h2 : ins₂[i]? with
    | none => rw [h1, h2] at hi; exact hi
    | some p2 =>
      rcases p1 with ⟨_, _⟩; rcases p2 with ⟨_, _⟩
      rw [h1, h2] at hi
      exact ⟨hi.1, hsub _ hi.2⟩

private theorem cacheRel_lookup {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    {c₁ : Cache V₁} {c₂ : Cache V₂} (h : CacheRel G c₁ c₂) (e : E) :
    match c₁.lookup e, c₂.lookup e with
    | none, none => True
    | some (r₁, s₁), some (r₂, s₂) => r₁ = r₂ ∧ SlotRel G s₁ s₂
    | _, _ => False := by
  induction h with
  | nil => trivial
  | @cons e' r' s₁ s₂ c₁ c₂ hs _ ih =>
    dsimp only [Cache.lookup]
    cases E.beq e' e with
    | false => exact ih
    | true => exact ⟨rfl, hs⟩

private theorem emitLoadLimb_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ : V₁ i64} {p₂ : V₂ i64} (off : Nat)
    {k₁ : V₁ i64 → Expr V₁ L₁ rs} {k₂ : V₂ i64 → Expr V₂ L₂ rs}
    (hp : ⟨i64, p₁, p₂⟩ ∈ G)
    (hk : ∀ G' (x₁ : V₁ i64) (x₂ : V₂ i64), (∀ z ∈ G, z ∈ G') → ⟨i64, x₁, x₂⟩ ∈ G' →
      Wf G' D (k₁ x₁) (k₂ x₂)) :
    Wf G D (emitLoadLimb p₁ off k₁) (emitLoadLimb p₂ off k₂) := by
  dsimp only [emitLoadLimb]
  by_cases hoff : off = 0
  · subst hoff
    refine .load i64 (.var hp) fun x₁ x₂ => ?_
    exact hk _ x₁ x₂ (fun _ hz => List.Mem.tail _ hz) (List.Mem.head _)
  · have hno : (off == 0) = false := beq_eq_false_iff_ne.mpr hoff
    rw [hno]
    refine .let_ (.mk (.add i64) (.cons (.var hp) (.cons (.imm _) .nil)))
      fun (a₁, ()) (a₂, ()) => ?_
    refine .load i64 (.var (List.Mem.head _)) fun x₁ x₂ => ?_
    exact hk _ x₁ x₂ (fun _ hz => List.Mem.tail _ (List.mem_append_right _ hz)) (List.Mem.head _)

private theorem emitAddW_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {sa₁ sb₁ : Slot V₁} {sa₂ sb₂ : Slot V₂}
    {k₁ : Slot V₁ → Expr V₁ L₁ rs} {k₂ : Slot V₂ → Expr V₂ L₂ rs}
    (ha : SlotRel G sa₁ sa₂) (hb : SlotRel G sb₁ sb₂)
    (hk : ∀ G' s₁ s₂, (∀ z ∈ G, z ∈ G') → SlotRel G' s₁ s₂ → Wf G' D (k₁ s₁) (k₂ s₂)) :
    Wf G D (emitAddW sa₁ sb₁ k₁) (emitAddW sa₂ sb₂ k₂) := by
  have haA := slotRel_loArg ha; have hbA := slotRel_loArg hb
  cases sa₁ <;> cases sa₂ <;> try exact False.elim ha
  all_goals cases sb₁ <;> cases sb₂ <;> try exact False.elim hb
  · subst ha; subst hb; exact hk G _ _ (fun _ h => h) rfl
  all_goals
    exact .let_ (.mk (.add i64) (.cons haA (.cons hbA .nil))) fun (r₁, ()) (r₂, ()) =>
      hk _ (.w r₁) (.w r₂) (fun _ hz => List.mem_append_right _ hz) (List.Mem.head _)

private theorem emitAddD_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {sa₁ sb₁ : Slot V₁} {sa₂ sb₂ : Slot V₂}
    {k₁ : Slot V₁ → Expr V₁ L₁ rs} {k₂ : Slot V₂ → Expr V₂ L₂ rs}
    (ha : SlotRel G sa₁ sa₂) (hb : SlotRel G sb₁ sb₂)
    (hk : ∀ G' s₁ s₂, (∀ z ∈ G, z ∈ G') → SlotRel G' s₁ s₂ → Wf G' D (k₁ s₁) (k₂ s₂)) :
    Wf G D (emitAddD sa₁ sb₁ k₁) (emitAddD sa₂ sb₂ k₂) := by
  have haA := slotRel_loArg ha; have hbA := slotRel_loArg hb
  have hfalse : ArgRel G .bool (.imm false) (.imm false) := .imm (t := .bool) false
  have hzero : ∀ (G' : Ctx V₁ V₂), ArgRel G' i64 (.imm 0#64) (.imm 0#64) :=
    fun _ => .imm (t := i64) 0#64
  cases sa₁ <;> cases sa₂ <;> try exact False.elim ha
  all_goals cases sb₁ <;> cases sb₂ <;> try exact False.elim hb
  · refine .let_ (.mk (.addc 64) (.cons haA (.cons hbA (.cons hfalse .nil))))
      fun (lo₁, c₁, ()) (lo₂, c₂, ()) => ?_
    refine .let_ (.mk (.ofBool 64) (.cons (.var (List.Mem.tail _ (List.Mem.head _))) .nil))
      fun (hi₁, ()) (hi₂, ()) => ?_
    exact hk _ (.d lo₁ hi₁) (.d lo₂ hi₂)
      (fun _ hz => List.mem_append_right _ (List.mem_append_right _ hz))
      ⟨List.mem_append_right _ (List.Mem.head _), List.Mem.head _⟩
  · refine .let_ (.mk (.addc 64) (.cons haA (.cons hbA (.cons hfalse .nil))))
      fun (lo₁, c₁, ()) (lo₂, c₂, ()) => ?_
    refine .let_ (.mk (.ofBool 64) (.cons (.var (List.Mem.tail _ (List.Mem.head _))) .nil))
      fun (hi₁, ()) (hi₂, ()) => ?_
    exact hk _ (.d lo₁ hi₁) (.d lo₂ hi₂)
      (fun _ hz => List.mem_append_right _ (List.mem_append_right _ hz))
      ⟨List.mem_append_right _ (List.Mem.head _), List.Mem.head _⟩
  · refine .let_ (.mk (.addc 64) (.cons (.var hb.1) (.cons haA (.cons hfalse .nil))))
      fun (lo₁, c₁, ()) (lo₂, c₂, ()) => ?_
    refine .let_ (.mk (.addc 64) (.cons (.var (List.Mem.tail _ (List.Mem.tail _ hb.2)))
        (.cons (hzero _) (.cons (.var (List.Mem.tail _ (List.Mem.head _))) .nil))))
      fun (hi₁, _, ()) (hi₂, _, ()) => ?_
    exact hk _ (.d lo₁ hi₁) (.d lo₂ hi₂)
      (fun _ hz => List.mem_append_right _ (List.mem_append_right _ hz))
      ⟨List.mem_append_right _ (List.Mem.head _), List.Mem.head _⟩
  · refine .let_ (.mk (.addc 64) (.cons haA (.cons hbA (.cons hfalse .nil))))
      fun (lo₁, c₁, ()) (lo₂, c₂, ()) => ?_
    refine .let_ (.mk (.ofBool 64) (.cons (.var (List.Mem.tail _ (List.Mem.head _))) .nil))
      fun (hi₁, ()) (hi₂, ()) => ?_
    exact hk _ (.d lo₁ hi₁) (.d lo₂ hi₂)
      (fun _ hz => List.mem_append_right _ (List.mem_append_right _ hz))
      ⟨List.mem_append_right _ (List.Mem.head _), List.Mem.head _⟩
  · refine .let_ (.mk (.addc 64) (.cons haA (.cons hbA (.cons hfalse .nil))))
      fun (lo₁, c₁, ()) (lo₂, c₂, ()) => ?_
    refine .let_ (.mk (.ofBool 64) (.cons (.var (List.Mem.tail _ (List.Mem.head _))) .nil))
      fun (hi₁, ()) (hi₂, ()) => ?_
    exact hk _ (.d lo₁ hi₁) (.d lo₂ hi₂)
      (fun _ hz => List.mem_append_right _ (List.mem_append_right _ hz))
      ⟨List.mem_append_right _ (List.Mem.head _), List.Mem.head _⟩
  · refine .let_ (.mk (.addc 64) (.cons (.var hb.1) (.cons haA (.cons hfalse .nil))))
      fun (lo₁, c₁, ()) (lo₂, c₂, ()) => ?_
    refine .let_ (.mk (.addc 64) (.cons (.var (List.Mem.tail _ (List.Mem.tail _ hb.2)))
        (.cons (hzero _) (.cons (.var (List.Mem.tail _ (List.Mem.head _))) .nil))))
      fun (hi₁, _, ()) (hi₂, _, ()) => ?_
    exact hk _ (.d lo₁ hi₁) (.d lo₂ hi₂)
      (fun _ hz => List.mem_append_right _ (List.mem_append_right _ hz))
      ⟨List.mem_append_right _ (List.Mem.head _), List.Mem.head _⟩
  · refine .let_ (.mk (.addc 64) (.cons (.var ha.1) (.cons hbA (.cons hfalse .nil))))
      fun (lo₁, c₁, ()) (lo₂, c₂, ()) => ?_
    refine .let_ (.mk (.addc 64) (.cons (.var (List.Mem.tail _ (List.Mem.tail _ ha.2)))
        (.cons (hzero _) (.cons (.var (List.Mem.tail _ (List.Mem.head _))) .nil))))
      fun (hi₁, _, ()) (hi₂, _, ()) => ?_
    exact hk _ (.d lo₁ hi₁) (.d lo₂ hi₂)
      (fun _ hz => List.mem_append_right _ (List.mem_append_right _ hz))
      ⟨List.mem_append_right _ (List.Mem.head _), List.Mem.head _⟩
  · refine .let_ (.mk (.addc 64) (.cons (.var ha.1) (.cons hbA (.cons hfalse .nil))))
      fun (lo₁, c₁, ()) (lo₂, c₂, ()) => ?_
    refine .let_ (.mk (.addc 64) (.cons (.var (List.Mem.tail _ (List.Mem.tail _ ha.2)))
        (.cons (hzero _) (.cons (.var (List.Mem.tail _ (List.Mem.head _))) .nil))))
      fun (hi₁, _, ()) (hi₂, _, ()) => ?_
    exact hk _ (.d lo₁ hi₁) (.d lo₂ hi₂)
      (fun _ hz => List.mem_append_right _ (List.mem_append_right _ hz))
      ⟨List.mem_append_right _ (List.Mem.head _), List.Mem.head _⟩
  · refine .let_ (.mk (.addc 64) (.cons (.var ha.1) (.cons (.var hb.1) (.cons hfalse .nil))))
      fun (lo₁, c₁, ()) (lo₂, c₂, ()) => ?_
    refine .let_ (.mk (.addc 64) (.cons (.var (List.mem_append_right _ ha.2))
        (.cons (.var (List.mem_append_right _ hb.2))
          (.cons (.var (List.Mem.tail _ (List.Mem.head _))) .nil))))
      fun (hi₁, _, ()) (hi₂, _, ()) => ?_
    exact hk _ (.d lo₁ hi₁) (.d lo₂ hi₂)
      (fun _ hz => List.mem_append_right _ (List.mem_append_right _ hz))
      ⟨List.mem_append_right _ (List.Mem.head _), List.Mem.head _⟩

private theorem emitSubW_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {sa₁ sb₁ : Slot V₁} {sa₂ sb₂ : Slot V₂}
    {k₁ : Slot V₁ → Expr V₁ L₁ rs} {k₂ : Slot V₂ → Expr V₂ L₂ rs}
    (ha : SlotRel G sa₁ sa₂) (hb : SlotRel G sb₁ sb₂)
    (hk : ∀ G' s₁ s₂, (∀ z ∈ G, z ∈ G') → SlotRel G' s₁ s₂ → Wf G' D (k₁ s₁) (k₂ s₂)) :
    Wf G D (emitSubW sa₁ sb₁ k₁) (emitSubW sa₂ sb₂ k₂) := by
  have haA := slotRel_loArg ha; have hbA := slotRel_loArg hb
  cases sa₁ <;> cases sa₂ <;> try exact False.elim ha
  all_goals cases sb₁ <;> cases sb₂ <;> try exact False.elim hb
  · subst ha; subst hb; exact hk G _ _ (fun _ h => h) rfl
  all_goals
    exact .let_ (.mk (.sub i64) (.cons haA (.cons hbA .nil))) fun (r₁, ()) (r₂, ()) =>
      hk _ (.w r₁) (.w r₂) (fun _ hz => List.mem_append_right _ hz) (List.Mem.head _)

private theorem emitMulW_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {sa₁ sb₁ : Slot V₁} {sa₂ sb₂ : Slot V₂}
    {k₁ : Slot V₁ → Expr V₁ L₁ rs} {k₂ : Slot V₂ → Expr V₂ L₂ rs}
    (ha : SlotRel G sa₁ sa₂) (hb : SlotRel G sb₁ sb₂)
    (hk : ∀ G' s₁ s₂, (∀ z ∈ G, z ∈ G') → SlotRel G' s₁ s₂ → Wf G' D (k₁ s₁) (k₂ s₂)) :
    Wf G D (emitMulW sa₁ sb₁ k₁) (emitMulW sa₂ sb₂ k₂) := by
  have haA := slotRel_loArg ha; have hbA := slotRel_loArg hb
  cases sa₁ <;> cases sa₂ <;> try exact False.elim ha
  all_goals cases sb₁ <;> cases sb₂ <;> try exact False.elim hb
  · subst ha; subst hb; exact hk G _ _ (fun _ h => h) rfl
  all_goals
    exact .let_ (.mk (.mul i64) (.cons haA (.cons hbA .nil))) fun (r₁, ()) (r₂, ()) =>
      hk _ (.w r₁) (.w r₂) (fun _ hz => List.mem_append_right _ hz) (List.Mem.head _)

private theorem emitMulD_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {sa₁ sb₁ : Slot V₁} {sa₂ sb₂ : Slot V₂}
    {k₁ : Slot V₁ → Expr V₁ L₁ rs} {k₂ : Slot V₂ → Expr V₂ L₂ rs}
    (ha : SlotRel G sa₁ sa₂) (hb : SlotRel G sb₁ sb₂)
    (hk : ∀ G' s₁ s₂, (∀ z ∈ G, z ∈ G') → SlotRel G' s₁ s₂ → Wf G' D (k₁ s₁) (k₂ s₂)) :
    Wf G D (emitMulD sa₁ sb₁ k₁) (emitMulD sa₂ sb₂ k₂) := by
  unfold emitMulD
  refine .let_ (.mk (.umulw 64) (.cons (slotRel_loArg ha) (.cons (slotRel_loArg hb) .nil)))
    fun (lo₁, hi₁, ()) (lo₂, hi₂, ()) => ?_
  exact hk _ (.d lo₁ hi₁) (.d lo₂ hi₂) (fun _ hz => List.mem_append_right _ hz)
    ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩

private theorem emitShr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {sa₁ : Slot V₁} {sa₂ : Slot V₂} (sh : Nat)
    {k₁ : Slot V₁ → Expr V₁ L₁ rs} {k₂ : Slot V₂ → Expr V₂ L₂ rs}
    (ha : SlotRel G sa₁ sa₂)
    (hk : ∀ G' s₁ s₂, (∀ z ∈ G, z ∈ G') → SlotRel G' s₁ s₂ → Wf G' D (k₁ s₁) (k₂ s₂)) :
    Wf G D (emitShr sa₁ sh k₁) (emitShr sa₂ sh k₂) := by
  cases sa₁ <;> cases sa₂ <;> try exact False.elim ha
  · subst ha
    dsimp only [emitShr]
    by_cases h64 : sh < 64
    · rw [ite_eq_left h64, ite_eq_left h64]; exact hk G _ _ (fun _ h => h) rfl
    · rw [ite_eq_right h64, ite_eq_right h64]; exact hk G _ _ (fun _ h => h) rfl
  · dsimp only [emitShr]
    by_cases h0 : sh = 0
    · subst h0; exact hk G _ _ (fun _ h => h) ha
    · have hb0 : (sh == 0) = false := beq_eq_false_iff_ne.mpr h0
      rw [hb0]
      by_cases h64 : sh < 64
      · rw [ite_eq_left h64, ite_eq_left h64]
        exact .let_ (.mk (.lshr i64) (.cons (.var ha) (.cons (.imm _) .nil)))
          fun (r₁, ()) (r₂, ()) =>
            hk _ (.w r₁) (.w r₂) (fun _ hz => List.mem_append_right _ hz) (List.Mem.head _)
      · rw [ite_eq_right h64, ite_eq_right h64]; exact hk G _ _ (fun _ h => h) rfl
  · dsimp only [emitShr]
    by_cases h0 : sh = 0
    · subst h0; exact hk G _ _ (fun _ h => h) ha.1
    · have hb0 : (sh == 0) = false := beq_eq_false_iff_ne.mpr h0
      rw [hb0]
      by_cases h64 : sh < 64
      · rw [ite_eq_left h64, ite_eq_left h64]
        exact .let_ (.mk (.fshr 64) (.cons (.var ha.2) (.cons (.var ha.1) (.cons (.imm _) .nil))))
          fun (r₁, ()) (r₂, ()) =>
            hk _ (.w r₁) (.w r₂) (fun _ hz => List.mem_append_right _ hz) (List.Mem.head _)
      · rw [ite_eq_right h64, ite_eq_right h64]
        by_cases heq64 : sh = 64
        · subst heq64; exact hk G _ _ (fun _ h => h) ha.2
        · have hb64 : (sh == 64) = false := beq_eq_false_iff_ne.mpr heq64
          rw [hb64]
          by_cases h128 : sh < 128
          · rw [ite_eq_left h128, ite_eq_left h128]
            exact .let_ (.mk (.lshr i64) (.cons (.var ha.2) (.cons (.imm _) .nil)))
              fun (r₁, ()) (r₂, ()) =>
                hk _ (.w r₁) (.w r₂) (fun _ hz => List.mem_append_right _ hz) (List.Mem.head _)
          · rw [ite_eq_right h128, ite_eq_right h128]
            exact hk G _ _ (fun _ h => h) rfl

private theorem emitLow_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {sa₁ : Slot V₁} {sa₂ : Slot V₂} (sh : Nat)
    {k₁ : Slot V₁ → Expr V₁ L₁ rs} {k₂ : Slot V₂ → Expr V₂ L₂ rs}
    (ha : SlotRel G sa₁ sa₂)
    (hk : ∀ G' s₁ s₂, (∀ z ∈ G, z ∈ G') → SlotRel G' s₁ s₂ → Wf G' D (k₁ s₁) (k₂ s₂)) :
    Wf G D (emitLow sa₁ sh k₁) (emitLow sa₂ sh k₂) := by
  by_cases h0 : sh = 0
  · subst h0; exact hk G _ _ (fun _ h => h) rfl
  · by_cases h64 : sh = 64
    · subst h64
      cases sa₁ <;> cases sa₂ <;> try exact False.elim ha
      · subst ha; exact hk G _ _ (fun _ h => h) rfl
      · exact hk G _ _ (fun _ h => h) ha
      · exact hk G _ _ (fun _ h => h) ha.1
    · have haA := slotRel_loArg ha
      have hb0 : (sh == 0) = false := beq_eq_false_iff_ne.mpr h0
      have hb64 : (sh == 64) = false := beq_eq_false_iff_ne.mpr h64
      cases sa₁ <;> cases sa₂ <;> try exact False.elim ha
      · subst ha
        dsimp only [emitLow]; rw [hb0, hb64]
        exact hk G _ _ (fun _ h => h) rfl
      · dsimp only [emitLow]; rw [hb0, hb64]
        exact .let_ (.mk (.and i64) (.cons haA (.cons (.imm _) .nil)))
          fun (r₁, ()) (r₂, ()) =>
            hk _ (.w r₁) (.w r₂) (fun _ hz => List.mem_append_right _ hz) (List.Mem.head _)
      · dsimp only [emitLow]; rw [hb0, hb64]
        exact .let_ (.mk (.and i64) (.cons haA (.cons (.imm _) .nil)))
          fun (r₁, ()) (r₂, ()) =>
            hk _ (.w r₁) (.w r₂) (fun _ hz => List.mem_append_right _ hz) (List.Mem.head _)

public theorem lowerRecK_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {B : Nat → Nat × Nat} {swapPred : E → Bool} {reload : Bool}
    {ins₁ : List (V₁ i64 × Nat)} {ins₂ : List (V₂ i64 × Nat)} {D : Ctx L₁ L₂} :
    ∀ (e : E) {G : Ctx V₁ V₂} {c₁ : Cache V₁} {c₂ : Cache V₂}
      {k₁ : (Nat × Nat) → Slot V₁ → Cache V₁ → Expr V₁ L₁ rs}
      {k₂ : (Nat × Nat) → Slot V₂ → Cache V₂ → Expr V₂ L₂ rs},
      InsRel G ins₁ ins₂ →
      CacheRel G c₁ c₂ →
      (∀ G' r s₁ s₂ c₁' c₂', (∀ z ∈ G, z ∈ G') → SlotRel G' s₁ s₂ → CacheRel G' c₁' c₂' →
        Wf G' D (k₁ r s₁ c₁') (k₂ r s₂ c₂')) →
      Wf G D (lowerRecK B ins₁ swapPred reload e c₁ k₁)
             (lowerRecK B ins₂ swapPred reload e c₂ k₂)
  | .var i, G, c₁, c₂, k₁, k₂, hins, hc, hk => by
    cases reload
    · dsimp only [lowerRecK]
      have hlu := cacheRel_lookup hc (.var i)
      cases h1 : c₁.lookup (.var i) with
      | none =>
        cases h2 : c₂.lookup (.var i) with
        | none =>
          have hi := hins.2 i
          cases hi1 : ins₁[i]? with
          | none =>
            cases hi2 : ins₂[i]? with
            | none => exact hk G _ _ _ _ _ (fun _ h => h) rfl hc
            | some _ => rw [hi1, hi2] at hi; exact False.elim hi
          | some p1 =>
            cases hi2 : ins₂[i]? with
            | none => rw [hi1, hi2] at hi; exact False.elim hi
            | some p2 =>
              rcases p1 with ⟨ptr1, off1⟩; rcases p2 with ⟨ptr2, off2⟩
              rw [hi1, hi2] at hi
              obtain ⟨rfl, hp⟩ := hi
              exact emitLoadLimb_wf _ hp fun G' x₁ x₂ hsub hx =>
                hk G' _ (.w x₁) (.w x₂) _ _ hsub hx (.cons hx (cacheRel_mono hsub hc))
        | some _ => rw [h1, h2] at hlu; exact False.elim hlu
      | some v1 =>
        cases h2 : c₂.lookup (.var i) with
        | none => rw [h1, h2] at hlu; exact False.elim hlu
        | some v2 =>
          rcases v1 with ⟨r1, s1⟩; rcases v2 with ⟨r2, s2⟩
          rw [h1, h2] at hlu
          obtain ⟨rfl, hs⟩ := hlu
          exact hk G _ _ _ _ _ (fun _ h => h) hs hc
    · dsimp only [lowerRecK]
      have hi := hins.2 i
      cases hi1 : ins₁[i]? with
      | none =>
        cases hi2 : ins₂[i]? with
        | none => exact hk G _ _ _ _ _ (fun _ h => h) rfl hc
        | some _ => rw [hi1, hi2] at hi; exact False.elim hi
      | some p1 =>
        cases hi2 : ins₂[i]? with
        | none => rw [hi1, hi2] at hi; exact False.elim hi
        | some p2 =>
          rcases p1 with ⟨ptr1, off1⟩; rcases p2 with ⟨ptr2, off2⟩
          rw [hi1, hi2] at hi
          obtain ⟨rfl, hp⟩ := hi
          exact emitLoadLimb_wf _ hp fun G' x₁ x₂ hsub hx =>
            hk G' _ (.w x₁) (.w x₂) _ _ hsub hx (cacheRel_mono hsub hc)
  | .const c, G, c₁, c₂, _, _, _, hc, hk =>
    hk G (c, c) _ _ _ _ (fun _ h => h) rfl hc
  | .add a b, G, c₁, c₂, k₁, k₂, hins, hc, hk => by
    dsimp only [lowerRecK]
    have hlu := cacheRel_lookup hc (.add a b)
    cases h1 : c₁.lookup (.add a b) with
    | none =>
      cases h2 : c₂.lookup (.add a b) with
      | none =>
        cases swapPred (.add a b)
        · dsimp only
          refine lowerRecK_wf a hins hc fun G₁ ra sa₁ sa₂ c₁' c₂' hsub1 hsa hc1 => ?_
          refine lowerRecK_wf b (insRel_mono hsub1 hins) hc1
            fun G₂ rb sb₁ sb₂ c₁'' c₂'' hsub2 hsb hc2 => ?_
          have hsa' := slotRel_mono hsub2 hsa
          by_cases hw : W64 ≤ ra.2 + rb.2
          · rw [ite_eq_left hw, ite_eq_left hw]
            exact emitAddD_wf hsa' hsb fun G₃ s₁ s₂ hsub3 hs =>
              hk G₃ _ s₁ s₂ _ _ (fun z hz => hsub3 z (hsub2 z (hsub1 z hz))) hs
                (.cons hs (cacheRel_mono hsub3 hc2))
          · rw [ite_eq_right hw, ite_eq_right hw]
            exact emitAddW_wf hsa' hsb fun G₃ s₁ s₂ hsub3 hs =>
              hk G₃ _ s₁ s₂ _ _ (fun z hz => hsub3 z (hsub2 z (hsub1 z hz))) hs
                (.cons hs (cacheRel_mono hsub3 hc2))
        · dsimp only
          refine lowerRecK_wf b hins hc fun G₁ rb sb₁ sb₂ c₁' c₂' hsub1 hsb hc1 => ?_
          refine lowerRecK_wf a (insRel_mono hsub1 hins) hc1
            fun G₂ ra sa₁ sa₂ c₁'' c₂'' hsub2 hsa hc2 => ?_
          have hsb' := slotRel_mono hsub2 hsb
          by_cases hw : W64 ≤ ra.2 + rb.2
          · rw [ite_eq_left hw, ite_eq_left hw]
            exact emitAddD_wf hsb' hsa fun G₃ s₁ s₂ hsub3 hs =>
              hk G₃ _ s₁ s₂ _ _ (fun z hz => hsub3 z (hsub2 z (hsub1 z hz))) hs
                (.cons hs (cacheRel_mono hsub3 hc2))
          · rw [ite_eq_right hw, ite_eq_right hw]
            exact emitAddW_wf hsb' hsa fun G₃ s₁ s₂ hsub3 hs =>
              hk G₃ _ s₁ s₂ _ _ (fun z hz => hsub3 z (hsub2 z (hsub1 z hz))) hs
                (.cons hs (cacheRel_mono hsub3 hc2))
      | some _ => rw [h1, h2] at hlu; exact False.elim hlu
    | some v1 =>
      cases h2 : c₂.lookup (.add a b) with
      | none => rw [h1, h2] at hlu; exact False.elim hlu
      | some v2 =>
        rcases v1 with ⟨r1, s1⟩; rcases v2 with ⟨r2, s2⟩
        rw [h1, h2] at hlu
        obtain ⟨rfl, hs⟩ := hlu
        exact hk G _ _ _ _ _ (fun _ h => h) hs hc
  | .sub a b, G, c₁, c₂, k₁, k₂, hins, hc, hk => by
    dsimp only [lowerRecK]
    have hlu := cacheRel_lookup hc (.sub a b)
    cases h1 : c₁.lookup (.sub a b) with
    | none =>
      cases h2 : c₂.lookup (.sub a b) with
      | none =>
        refine lowerRecK_wf a hins hc fun G₁ ra sa₁ sa₂ c₁' c₂' hsub1 hsa hc1 => ?_
        refine lowerRecK_wf b (insRel_mono hsub1 hins) hc1
          fun G₂ rb sb₁ sb₂ c₁'' c₂'' hsub2 hsb hc2 => ?_
        exact emitSubW_wf (slotRel_mono hsub2 hsa) hsb fun G₃ s₁ s₂ hsub3 hs =>
          hk G₃ _ s₁ s₂ _ _ (fun z hz => hsub3 z (hsub2 z (hsub1 z hz))) hs
            (.cons hs (cacheRel_mono hsub3 hc2))
      | some _ => rw [h1, h2] at hlu; exact False.elim hlu
    | some v1 =>
      cases h2 : c₂.lookup (.sub a b) with
      | none => rw [h1, h2] at hlu; exact False.elim hlu
      | some v2 =>
        rcases v1 with ⟨r1, s1⟩; rcases v2 with ⟨r2, s2⟩
        rw [h1, h2] at hlu
        obtain ⟨rfl, hs⟩ := hlu
        exact hk G _ _ _ _ _ (fun _ h => h) hs hc
  | .mul a b, G, c₁, c₂, k₁, k₂, hins, hc, hk => by
    dsimp only [lowerRecK]
    have hlu := cacheRel_lookup hc (.mul a b)
    cases h1 : c₁.lookup (.mul a b) with
    | none =>
      cases h2 : c₂.lookup (.mul a b) with
      | none =>
        cases swapPred (.mul a b)
        · dsimp only
          refine lowerRecK_wf a hins hc fun G₁ ra sa₁ sa₂ c₁' c₂' hsub1 hsa hc1 => ?_
          refine lowerRecK_wf b (insRel_mono hsub1 hins) hc1
            fun G₂ rb sb₁ sb₂ c₁'' c₂'' hsub2 hsb hc2 => ?_
          have hsa' := slotRel_mono hsub2 hsa
          by_cases hw : W64 ≤ ra.2 * rb.2
          · rw [ite_eq_left hw, ite_eq_left hw]
            exact emitMulD_wf hsa' hsb fun G₃ s₁ s₂ hsub3 hs =>
              hk G₃ _ s₁ s₂ _ _ (fun z hz => hsub3 z (hsub2 z (hsub1 z hz))) hs
                (.cons hs (cacheRel_mono hsub3 hc2))
          · rw [ite_eq_right hw, ite_eq_right hw]
            exact emitMulW_wf hsa' hsb fun G₃ s₁ s₂ hsub3 hs =>
              hk G₃ _ s₁ s₂ _ _ (fun z hz => hsub3 z (hsub2 z (hsub1 z hz))) hs
                (.cons hs (cacheRel_mono hsub3 hc2))
        · dsimp only
          refine lowerRecK_wf b hins hc fun G₁ rb sb₁ sb₂ c₁' c₂' hsub1 hsb hc1 => ?_
          refine lowerRecK_wf a (insRel_mono hsub1 hins) hc1
            fun G₂ ra sa₁ sa₂ c₁'' c₂'' hsub2 hsa hc2 => ?_
          have hsb' := slotRel_mono hsub2 hsb
          by_cases hw : W64 ≤ ra.2 * rb.2
          · rw [ite_eq_left hw, ite_eq_left hw]
            exact emitMulD_wf hsb' hsa fun G₃ s₁ s₂ hsub3 hs =>
              hk G₃ _ s₁ s₂ _ _ (fun z hz => hsub3 z (hsub2 z (hsub1 z hz))) hs
                (.cons hs (cacheRel_mono hsub3 hc2))
          · rw [ite_eq_right hw, ite_eq_right hw]
            exact emitMulW_wf hsb' hsa fun G₃ s₁ s₂ hsub3 hs =>
              hk G₃ _ s₁ s₂ _ _ (fun z hz => hsub3 z (hsub2 z (hsub1 z hz))) hs
                (.cons hs (cacheRel_mono hsub3 hc2))
      | some _ => rw [h1, h2] at hlu; exact False.elim hlu
    | some v1 =>
      cases h2 : c₂.lookup (.mul a b) with
      | none => rw [h1, h2] at hlu; exact False.elim hlu
      | some v2 =>
        rcases v1 with ⟨r1, s1⟩; rcases v2 with ⟨r2, s2⟩
        rw [h1, h2] at hlu
        obtain ⟨rfl, hs⟩ := hlu
        exact hk G _ _ _ _ _ (fun _ h => h) hs hc
  | .shr a sh, G, c₁, c₂, k₁, k₂, hins, hc, hk => by
    dsimp only [lowerRecK]
    have hlu := cacheRel_lookup hc (.shr a sh)
    cases h1 : c₁.lookup (.shr a sh) with
    | none =>
      cases h2 : c₂.lookup (.shr a sh) with
      | none =>
        refine lowerRecK_wf a hins hc fun G₁ ra sa₁ sa₂ c₁' c₂' hsub1 hsa hc1 => ?_
        exact emitShr_wf sh hsa fun G₂ s₁ s₂ hsub2 hs =>
          hk G₂ _ s₁ s₂ _ _ (fun z hz => hsub2 z (hsub1 z hz)) hs
            (.cons hs (cacheRel_mono hsub2 hc1))
      | some _ => rw [h1, h2] at hlu; exact False.elim hlu
    | some v1 =>
      cases h2 : c₂.lookup (.shr a sh) with
      | none => rw [h1, h2] at hlu; exact False.elim hlu
      | some v2 =>
        rcases v1 with ⟨r1, s1⟩; rcases v2 with ⟨r2, s2⟩
        rw [h1, h2] at hlu
        obtain ⟨rfl, hs⟩ := hlu
        exact hk G _ _ _ _ _ (fun _ h => h) hs hc
  | .low a sh, G, c₁, c₂, k₁, k₂, hins, hc, hk => by
    dsimp only [lowerRecK]
    have hlu := cacheRel_lookup hc (.low a sh)
    cases h1 : c₁.lookup (.low a sh) with
    | none =>
      cases h2 : c₂.lookup (.low a sh) with
      | none =>
        refine lowerRecK_wf a hins hc fun G₁ ra sa₁ sa₂ c₁' c₂' hsub1 hsa hc1 => ?_
        exact emitLow_wf sh hsa fun G₂ s₁ s₂ hsub2 hs =>
          hk G₂ _ s₁ s₂ _ _ (fun z hz => hsub2 z (hsub1 z hz)) hs
            (.cons hs (cacheRel_mono hsub2 hc1))
      | some _ => rw [h1, h2] at hlu; exact False.elim hlu
    | some v1 =>
      cases h2 : c₂.lookup (.low a sh) with
      | none => rw [h1, h2] at hlu; exact False.elim hlu
      | some v2 =>
        rcases v1 with ⟨r1, s1⟩; rcases v2 with ⟨r2, s2⟩
        rw [h1, h2] at hlu
        obtain ⟨rfl, hs⟩ := hlu
        exact hk G _ _ _ _ _ (fun _ h => h) hs hc

public theorem preLowerK_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {B : Nat → Nat × Nat} {swapPred : E → Bool} {reload : Bool}
    {ins₁ : List (V₁ i64 × Nat)} {ins₂ : List (V₂ i64 × Nat)} {D : Ctx L₁ L₂} :
    ∀ (pre : List E) {G : Ctx V₁ V₂} {c₁ : Cache V₁} {c₂ : Cache V₂}
      {k₁ : Cache V₁ → Expr V₁ L₁ rs} {k₂ : Cache V₂ → Expr V₂ L₂ rs},
      InsRel G ins₁ ins₂ →
      CacheRel G c₁ c₂ →
      (∀ G' c₁' c₂', (∀ z ∈ G, z ∈ G') → CacheRel G' c₁' c₂' → Wf G' D (k₁ c₁') (k₂ c₂')) →
      Wf G D (preLowerK B ins₁ swapPred reload pre c₁ k₁)
             (preLowerK B ins₂ swapPred reload pre c₂ k₂)
  | [], G, c₁, c₂, _, _, _, hc, hk => hk G c₁ c₂ (fun _ h => h) hc
  | e :: rest, G, c₁, c₂, _, _, hins, hc, hk => by
    dsimp only [preLowerK]
    cases e.check B
    · exact preLowerK_wf rest hins hc hk
    · exact lowerRecK_wf e hins hc fun G₁ _ _ _ c₁' c₂' hsub1 _ hc1 =>
        preLowerK_wf rest (insRel_mono hsub1 hins) hc1 fun G₂ c₁'' c₂'' hsub2 hc2 =>
          hk G₂ c₁'' c₂'' (fun z hz => hsub2 z (hsub1 z hz)) hc2

public theorem lowerListK_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {B : Nat → Nat × Nat} {swapPred : E → Bool} {reload : Bool}
    {ins₁ : List (V₁ i64 × Nat)} {ins₂ : List (V₂ i64 × Nat)} {D : Ctx L₁ L₂} :
    ∀ (es : List E) {G : Ctx V₁ V₂} {c₁ : Cache V₁} {c₂ : Cache V₂}
      {k₁ : List (Slot V₁) → Cache V₁ → Expr V₁ L₁ rs}
      {k₂ : List (Slot V₂) → Cache V₂ → Expr V₂ L₂ rs},
      InsRel G ins₁ ins₂ →
      CacheRel G c₁ c₂ →
      (∀ G' ss₁ ss₂ c₁' c₂', (∀ z ∈ G, z ∈ G') → SlotListRel G' ss₁ ss₂ → CacheRel G' c₁' c₂' →
        Wf G' D (k₁ ss₁ c₁') (k₂ ss₂ c₂')) →
      Wf G D (lowerListK B ins₁ swapPred reload es c₁ k₁)
             (lowerListK B ins₂ swapPred reload es c₂ k₂)
  | [], G, c₁, c₂, _, _, _, hc, hk => hk G [] [] c₁ c₂ (fun _ h => h) .nil hc
  | e :: rest, G, c₁, c₂, _, _, hins, hc, hk => by
    dsimp only [lowerListK, lowerCoreK]
    refine lowerRecK_wf e hins hc fun G₁ _ s₁ s₂ c₁' c₂' hsub1 hs hc1 => ?_
    refine lowerListK_wf rest (insRel_mono hsub1 hins) hc1
      fun G₂ ss₁ ss₂ c₁'' c₂'' hsub2 hss hc2 => ?_
    exact hk G₂ (s₁ :: ss₁) (s₂ :: ss₂) c₁'' c₂'' (fun z hz => hsub2 z (hsub1 z hz))
      (.cons (slotRel_mono hsub2 hs) hss) hc2

public theorem lowerListSchedK_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {B : Nat → Nat × Nat} (order swap : List Nat) (reload : Bool)
    {ins₁ : List (V₁ i64 × Nat)} {ins₂ : List (V₂ i64 × Nat)} {D : Ctx L₁ L₂}
    {G : Ctx V₁ V₂} {es : List E} {c₁ : Cache V₁} {c₂ : Cache V₂}
    {k₁ : List (Slot V₁) → Cache V₁ → Expr V₁ L₁ rs}
    {k₂ : List (Slot V₂) → Cache V₂ → Expr V₂ L₂ rs}
    (hins : InsRel G ins₁ ins₂) (hc : CacheRel G c₁ c₂)
    (hk : ∀ G' ss₁ ss₂ c₁' c₂', (∀ z ∈ G, z ∈ G') → SlotListRel G' ss₁ ss₂ → CacheRel G' c₁' c₂' →
      Wf G' D (k₁ ss₁ c₁') (k₂ ss₂ c₂')) :
    Wf G D (lowerListSchedK B ins₁ order swap reload es c₁ k₁)
           (lowerListSchedK B ins₂ order swap reload es c₂ k₂) := by
  unfold lowerListSchedK
  exact preLowerK_wf _ hins hc fun G₁ c₁' c₂' hsub1 hc1 =>
    lowerListK_wf es (insRel_mono hsub1 hins) hc1 fun G₂ ss₁ ss₂ c₁'' c₂'' hsub2 hss hc2 =>
      hk G₂ ss₁ ss₂ c₁'' c₂'' (fun z hz => hsub2 z (hsub1 z hz)) hss hc2

/-- Computable gate checking that every expression in `es` fits in `< 2^64` under `B`. -/
@[expose] public def checkExprsFit64 (B : Nat → Nat × Nat) (es : List E) : Bool :=
  es.all fun e =>
    match e.rng B with
    | some (_, hi) => decide (hi < W64)
    | none => false

public theorem checkExprsFit64_ok {B : Nat → Nat × Nat} {es : List E}
    (h : checkExprsFit64 B es = true) :
    ∀ e ∈ es, ∃ lo hi, e.rng B = some (lo, hi) ∧ hi < W64 := by
  intro e he
  unfold checkExprsFit64 at h
  rw [List.all_eq_true] at h
  have he' := h e he
  cases hr : e.rng B with
  | none => rw [hr] at he'; cases he'
  | some p =>
    rcases p with ⟨lo, hi⟩
    rw [hr] at he'
    exact ⟨lo, hi, rfl, of_decide_eq_true he'⟩

/-- Canonical `n`-limb binary input environment mapping `0..n-1 ↦ as` and `n..2n-1 ↦ bs`. -/
public abbrev mkBinEnvN (n : Nat) (as bs : List (BitVec 64)) (i : Nat) : Nat :=
  if i < n then (as[i]?.getD 0#64).toNat
  else if i < 2 * n then (bs[i - n]?.getD 0#64).toNat
  else 0

/-- Canonical `n`-limb unary input environment mapping `0..n-1 ↦ as`. -/
public abbrev mkUnaryEnvN (n : Nat) (as : List (BitVec 64)) (i : Nat) : Nat :=
  if i < n then (as[i]?.getD 0#64).toNat else 0

public theorem list_eq_of_map_ofNat {xs ys : List Nat}
    (h : xs.map Int.ofNat = ys.map Int.ofNat) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at h ⊢
  | cons x xt ih =>
    cases ys with
    | nil => simp at h
    | cons y yt =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Int.ofNat.inj h.1, ih h.2]

end LeanQbe.T.Examples.FiatCrypto.Core
