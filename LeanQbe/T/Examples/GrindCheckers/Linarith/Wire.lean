/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# `GrindCheckers.Linarith.Wire`: `LFK1` and `ORD1` Wire Formats, Kernel Denoters & Soundness

Arch-free, pure-Lean (`<= std3`, Lean core only) binary wire formats, kernel-fast linear
denotations (`Nat.rec` + `Nat.shiftRight`/`Nat.land` ONLY), and algebraic soundness theorems
for Priority #1A of the `grind` C0 checkers initiative:

1. **`LFK1` (Monolithic `Linarith` Farkas Format, magic `0x314B464C`):**
   - `probBA`: `[h0, h1]` header (`magic | nVars << 32`, `nHyps | totTerms << 32`) followed by
     `nHyps` variable-length hypotheses `[kind | nTerms << 8, (var_0, coeff_0), ...]`.
   - `hypsHoldK ctx prob.n`: linear `O(|prob|)` kernel denotation over any
     `[IntModule α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]`.
   - `farkas_unsat_sound`: if weighted sum of hypothesis coefficients vanishes for every variable,
     all non-equality weights are `≥ 0`, and some strict (`< 0`) hypothesis has weight `> 0`,
     then `hypsHold` implies `False`.

2. **`ORD1` (Direct Difference-Logic / Order Format, magic `0x3144524F`):**
   - `probBA`: `[h0, h1]` header (`magic | nVars << 32`, `nEdges`) followed by `nEdges` 16-byte
     edge records `(u | v << 32, k)` representing `ctx.get u ≤ ctx.get v + Int.cast k`.
   - `orderHypsHoldK ctx prob.n`: linear `O(|prob|)` kernel denotation over any
     `[LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsPreorder α] [Ring α] [OrderedRing α]`.
   - `bellman_ford_unsat_sound`: direct negative-cycle soundness via pigeonhole principle on
     `nVars`-step walks and `Lean.Grind.Order.le_unsat_k` (zero external certificate!).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std Lean.Grind Lean.Grind.Linarith

/-! ## 1. Common 64-Bit Stream & Two's-Complement Helpers -/

/-- `LFK1` magic constant (`'LFK1'` little-endian = `0x314B464C`). -/
abbrev lfkMagic : Nat := 0x314B464C

/-- `ORD1` magic constant (`'ORD1'` little-endian = `0x3144524F`). -/
abbrev ordMagic : Nat := 0x3144524F

/-- Mask for low 64 bits (`2^64 - 1`). -/
abbrev mask64 : Nat := 18446744073709551615

/-- Mask for low 32 bits (`2^32 - 1`). -/
abbrev mask32 : Nat := 4294967295

/-- Mask for low 24 bits (`2^24 - 1`). -/
abbrev mask24 : Nat := 16777215

/-- Mask for low 8 bits (`2^8 - 1`). -/
abbrev mask8 : Nat := 255

/-- Signed two's-complement value of a 64-bit word `w < 2^64` (kernel-fast via `Bool.rec`). -/
noncomputable def coefK (w : Nat) : Int :=
  Bool.rec (Int.negSucc (Nat.sub 18446744073709551615 w)) (Int.ofNat w)
    (Nat.blt w 9223372036854775808)

/-- Little-endian `Nat` stream of a list of 64-bit words. -/
def streamOf : List (BitVec 64) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * streamOf ws

theorem coefK_eq_toInt (w : BitVec 64) : coefK w.toNat = w.toInt := by
  unfold coefK
  have hlt := w.isLt
  by_cases h : w.toNat < 9223372036854775808
  · have hb : Nat.blt w.toNat 9223372036854775808 = true := by
      rw [Nat.blt_eq]; exact h
    rw [hb]
    show Int.ofNat w.toNat = w.toInt
    rw [BitVec.toInt_eq_toNat_cond]
    have h2 : 2 * w.toNat < 2 ^ 64 := by omega
    simp [h2]
  · have hb : Nat.blt w.toNat 9223372036854775808 = false := by
      cases h' : Nat.blt w.toNat 9223372036854775808
      · rfl
      · rw [Nat.blt_eq] at h'; exact absurd h' h
    rw [hb]
    show Int.negSucc (18446744073709551615 - w.toNat) = w.toInt
    rw [BitVec.toInt_eq_toNat_cond]
    have h2 : ¬ 2 * w.toNat < 2 ^ 64 := by omega
    simp only [h2, ↓reduceIte]
    omega

theorem land_mask64 (n : Nat) : Nat.land n mask64 = n % 2 ^ 64 := by
  change n &&& (2 ^ 64 - 1) = n % 2 ^ 64
  exact Nat.and_two_pow_sub_one_eq_mod n 64

theorem land_mask32 (n : Nat) : Nat.land n mask32 = n % 2 ^ 32 := by
  change n &&& (2 ^ 32 - 1) = n % 2 ^ 32
  exact Nat.and_two_pow_sub_one_eq_mod n 32

theorem land_mask24 (n : Nat) : Nat.land n mask24 = n % 2 ^ 24 := by
  change n &&& (2 ^ 24 - 1) = n % 2 ^ 24
  exact Nat.and_two_pow_sub_one_eq_mod n 24

theorem land_mask8 (n : Nat) : Nat.land n mask8 = n % 2 ^ 8 := by
  change n &&& (2 ^ 8 - 1) = n % 2 ^ 8
  exact Nat.and_two_pow_sub_one_eq_mod n 8

theorem shiftRight_streamOf_drop (ws : List (BitVec 64)) :
    ∀ k, Nat.shiftRight (streamOf ws) (64 * k) = streamOf (ws.drop k)
  | 0 => by simp [Nat.shiftRight]
  | k + 1 => by
    cases ws with
    | nil =>
      change streamOf [] >>> (64 * (k + 1)) = streamOf []
      simp [streamOf, Nat.shiftRight_eq_div_pow]
    | cons w rest =>
      rw [show 64 * (k + 1) = 64 + 64 * k by omega]
      change (streamOf (w :: rest)) >>> (64 + 64 * k) = _
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      have hdiv : streamOf (w :: rest) / 2 ^ 64 = streamOf rest := by
        simp only [streamOf]
        rw [Nat.mul_comm (2 ^ 64), Nat.add_mul_div_right _ _ (by decide)]
        rw [Nat.div_eq_of_lt w.isLt, Nat.zero_add]
      rw [hdiv, ← Nat.shiftRight_eq_div_pow]
      exact shiftRight_streamOf_drop rest k

theorem land_mask64_streamOf_cons (w : BitVec 64) (ws : List (BitVec 64)) :
    Nat.land (streamOf (w :: ws)) mask64 = w.toNat := by
  rw [land_mask64, streamOf, Nat.mul_comm (2 ^ 64), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt w.isLt]

theorem streamOf_getD_eq (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length) :
    Nat.land (Nat.shiftRight (streamOf ws) (64 * k)) mask64 = (ws[k]'hk).toNat := by
  rw [shiftRight_streamOf_drop]
  have hdrop : ws.drop k = ws[k] :: ws.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hdrop, land_mask64_streamOf_cons]

theorem shiftRight_add_eq (n a b : Nat) :
    Nat.shiftRight (Nat.shiftRight n a) b = Nat.shiftRight n (a + b) := by
  change (n >>> a) >>> b = n >>> (a + b)
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_add]

/-! ## 2. `LFK1` Kernel-Fast Denotation (`polyStreamK`, `hypsHoldK`) -/

/-- Kernel-fast linear-combination denotation of `nTerms` `(var, coeff)` pairs from `s`. -/
noncomputable def polyStreamK {α : Type} [IntModule α] (ctx : Context α)
    (nTerms : Nat) : Nat → α :=
  Nat.rec (fun _ => (0 : α))
    (fun _ ih s =>
      coefK (Nat.land (Nat.shiftRight s 64) mask64) • ctx.get (Nat.land s mask64) +
        ih (Nat.shiftRight s 128))
    nTerms

/-- Single hypothesis proposition from kind tag (`0 => ≤ 0`, `1 => < 0`, `else => = 0`). -/
noncomputable def hypPropK {α : Type} [IntModule α] [LE α] [LT α]
    (kind : Nat) (p : α) : Prop :=
  Bool.rec
    (Bool.rec (p = 0) (p < 0) (Nat.beq kind 1))
    (p ≤ 0)
    (Nat.beq kind 0)

/-- Kernel-fast conjunction of `nHyps` hypotheses starting at stream `r`. -/
noncomputable def hypsLoopK {α : Type} [IntModule α] [LE α] [LT α]
    (ctx : Context α) (nHyps : Nat) : Nat → Prop :=
  Nat.rec (fun _ => True)
    (fun _ ih s =>
      let hw := Nat.land s mask64
      let k := Nat.land (Nat.shiftRight hw 8) mask24
      hypPropK (Nat.land hw mask8) (polyStreamK ctx k (Nat.shiftRight s 64)) ∧
        ih (Nat.shiftRight s (Nat.add 64 (Nat.mul 128 k))))
    nHyps

/-- Top-level kernel-fast denotation of all hypotheses in an `LFK1` `prob.n` literal. -/
noncomputable def hypsHoldK {α : Type} [IntModule α] [LE α] [LT α]
    (ctx : Context α) (probN : Nat) : Prop :=
  hypsLoopK ctx (Nat.land (Nat.shiftRight probN 64) mask32) (Nat.shiftRight probN 128)

/-! ## 3. `LFK1` Word-Stream Specification & Agreement with `hypsHoldK` -/

/-- A single linear term `(var, coeff)`. -/
structure LinTerm where
  var : Nat
  coeff : Int
  deriving DecidableEq, Repr

/-- Kind of linear hypothesis (`≤ 0`, `< 0`, or `= 0`). -/
inductive HypKind where
  | le
  | lt
  | eq
  deriving DecidableEq, Repr

/-- A parsed linear hypothesis over variables `0 .. nVars - 1`. -/
structure LinHyp where
  kind : HypKind
  terms : List LinTerm
  deriving DecidableEq, Repr

/-- Decode `nt` terms `(var, coeff)` starting at word offset `off` in `ws`. -/
def decodeTerms (ws : List (BitVec 64)) (off : Nat) : Nat → List LinTerm
  | 0 => []
  | nt + 1 =>
    let v := (ws.getD off 0#64).toNat
    let c := (ws.getD (off + 1) 0#64).toInt
    ⟨v, c⟩ :: decodeTerms ws (off + 2) nt

/-- Decode a `HypKind` from its 8-bit tag (`0 = le`, `1 = lt`, `2 = eq`). -/
def decodeKind (tag : Nat) : Option HypKind :=
  if tag = 0 then some .le
  else if tag = 1 then some .lt
  else if tag = 2 then some .eq
  else none

/-- Decode `nHyps` hypotheses from `ws` at word offset `off`, returning `(hyps, endOff)`. -/
def decodeHyps (ws : List (BitVec 64)) : Nat → Nat → Option (List LinHyp × Nat)
  | 0, off => some ([], off)
  | n + 1, off =>
    if off < ws.length then
      let hw := (ws.getD off 0#64).toNat
      let kindTag := hw % 256
      let nt := (hw / 256) % 2 ^ 24
      match decodeKind kindTag with
      | none => none
      | some k =>
        if off + 1 + 2 * nt ≤ ws.length then
          let ts := decodeTerms ws (off + 1) nt
          match decodeHyps ws n (off + 1 + 2 * nt) with
          | none => none
          | some (rest, endOff) => some (⟨k, ts⟩ :: rest, endOff)
        else none
    else none

/-- Denotation of a term list over `[IntModule α]`. -/
def denoteTerms {α : Type} [IntModule α] (ctx : Context α) : List LinTerm → α
  | [] => 0
  | t :: ts => t.coeff • ctx.get t.var + denoteTerms ctx ts

/-- Semantic proposition of a single `LinHyp`. -/
def LinHyp.holds {α : Type} [IntModule α] [LE α] [LT α]
    (ctx : Context α) (h : LinHyp) : Prop :=
  match h.kind with
  | .le => denoteTerms ctx h.terms ≤ 0
  | .lt => denoteTerms ctx h.terms < 0
  | .eq => denoteTerms ctx h.terms = 0

/-- Conjunction of semantic propositions for a list of `LinHyp`s. -/
def hypsHold {α : Type} [IntModule α] [LE α] [LT α]
    (ctx : Context α) : List LinHyp → Prop
  | [] => True
  | h :: hs => h.holds ctx ∧ hypsHold ctx hs

theorem polyStreamK_streamOf_eq {α : Type} [IntModule α] (ctx : Context α)
    (ws : List (BitVec 64)) :
    ∀ (nt off : Nat), off + 2 * nt ≤ ws.length →
      polyStreamK ctx nt (Nat.shiftRight (streamOf ws) (64 * off)) =
        denoteTerms ctx (decodeTerms ws off nt)
  | 0, _, _ => rfl
  | nt + 1, off, hle => by
    show coefK (Nat.land (Nat.shiftRight (Nat.shiftRight (streamOf ws) (64 * off)) 64) mask64) •
        ctx.get (Nat.land (Nat.shiftRight (streamOf ws) (64 * off)) mask64) +
      polyStreamK ctx nt (Nat.shiftRight (Nat.shiftRight (streamOf ws) (64 * off)) 128) = _
    have hv : Nat.land (Nat.shiftRight (streamOf ws) (64 * off)) mask64 =
        (ws.getD off 0#64).toNat := by
      rw [streamOf_getD_eq ws off (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hc : Nat.land (Nat.shiftRight (Nat.shiftRight (streamOf ws) (64 * off)) 64) mask64 =
        (ws.getD (off + 1) 0#64).toNat := by
      rw [shiftRight_add_eq, show 64 * off + 64 = 64 * (off + 1) by omega]
      rw [streamOf_getD_eq ws (off + 1) (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hrest : Nat.shiftRight (Nat.shiftRight (streamOf ws) (64 * off)) 128 =
        Nat.shiftRight (streamOf ws) (64 * (off + 2)) := by
      rw [shiftRight_add_eq, show 64 * off + 128 = 64 * (off + 2) by omega]
    rw [hv, hc, hrest, coefK_eq_toInt, polyStreamK_streamOf_eq ctx ws nt (off + 2) (by omega)]
    rfl

private theorem hypPropK_eq_holds {α : Type} [IntModule α] [LE α] [LT α]
    (ctx : Context α) {tag : Nat} {k : HypKind} {ts : List LinTerm}
    (hk : decodeKind tag = some k) :
    hypPropK tag (denoteTerms ctx ts) = LinHyp.holds ctx ⟨k, ts⟩ := by
  unfold decodeKind at hk
  by_cases h0 : tag = 0
  · subst h0; simp at hk; subst hk; rfl
  · by_cases h1 : tag = 1
    · subst h1; simp at hk; subst hk; rfl
    · by_cases h2 : tag = 2
      · subst h2; simp at hk; subst hk; rfl
      · simp [h0, h1, h2] at hk

theorem hypsLoopK_streamOf_eq {α : Type} [IntModule α] [LE α] [LT α]
    (ctx : Context α) (ws : List (BitVec 64)) :
    ∀ (nHyps off : Nat) {hyps : List LinHyp} {endOff : Nat},
      decodeHyps ws nHyps off = some (hyps, endOff) →
      hypsLoopK ctx nHyps (Nat.shiftRight (streamOf ws) (64 * off)) = hypsHold ctx hyps
  | 0, _, _, _, hdec => by
    simp [decodeHyps] at hdec; rcases hdec with ⟨rfl, _⟩; rfl
  | n + 1, off, hyps, endOff, hdec => by
    unfold decodeHyps at hdec
    dsimp only at hdec
    split at hdec
    · rename_i hoff
      split at hdec
      · cases hdec
      · rename_i k hdk
        split at hdec
        · rename_i hlen
          split at hdec
          · cases hdec
          · rename_i rest endOff' hrest
            injection hdec with hpair
            injection hpair with hhyps _
            subst hhyps
            have hhw : Nat.land (Nat.shiftRight (streamOf ws) (64 * off)) mask64 =
                (ws.getD off 0#64).toNat := by
              rw [streamOf_getD_eq ws off hoff, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hoff, Option.getD_some]
            have htag : Nat.land (ws.getD off 0#64).toNat mask8 =
                (ws.getD off 0#64).toNat % 256 := land_mask8 _
            have hnt : Nat.land (Nat.shiftRight (ws.getD off 0#64).toNat 8) mask24 =
                ((ws.getD off 0#64).toNat / 256) % 2 ^ 24 := by
              rw [land_mask24]
              change ((ws.getD off 0#64).toNat >>> 8) % 2 ^ 24 = _
              rw [Nat.shiftRight_eq_div_pow]
            let nt := ((ws.getD off 0#64).toNat / 256) % 2 ^ 24
            have hp : Nat.shiftRight (Nat.shiftRight (streamOf ws) (64 * off)) 64 =
                Nat.shiftRight (streamOf ws) (64 * (off + 1)) := by
              rw [shiftRight_add_eq, show 64 * off + 64 = 64 * (off + 1) by omega]
            have hnext : Nat.shiftRight (Nat.shiftRight (streamOf ws) (64 * off))
                (Nat.add 64 (Nat.mul 128 nt)) =
                Nat.shiftRight (streamOf ws) (64 * (off + 1 + 2 * nt)) := by
              rw [shiftRight_add_eq]
              congr 1
              change 64 * off + (64 + 128 * nt) = 64 * (off + 1 + 2 * nt)
              omega
            show (let hw := Nat.land (Nat.shiftRight (streamOf ws) (64 * off)) mask64
                  let k' := Nat.land (Nat.shiftRight hw 8) mask24
                  hypPropK (Nat.land hw mask8)
                    (polyStreamK ctx k'
                      (Nat.shiftRight (Nat.shiftRight (streamOf ws) (64 * off)) 64)) ∧
                  hypsLoopK ctx n (Nat.shiftRight (Nat.shiftRight (streamOf ws) (64 * off))
                    (Nat.add 64 (Nat.mul 128 k')))) = _
            dsimp only
            rw [hhw, htag, hnt]
            rw [hp, hnext, polyStreamK_streamOf_eq ctx ws nt (off + 1) hlen,
              hypPropK_eq_holds ctx hdk, hypsLoopK_streamOf_eq ctx ws n (off + 1 + 2 * nt) hrest]
            rfl
        · cases hdec
    · cases hdec

/-- Bridge from `hypsHoldK ctx (streamOf ws)` to `hypsHold ctx hyps` when `decodeHyps` succeeds. -/
theorem hypsHoldK_streamOf_eq {α : Type} [IntModule α] [LE α] [LT α]
    (ctx : Context α) (ws : List (BitVec 64)) {hyps : List LinHyp} {endOff : Nat}
    (hlen : 2 ≤ ws.length)
    (hdec : decodeHyps ws ((ws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hyps, endOff)) :
    hypsHoldK ctx (streamOf ws) = hypsHold ctx hyps := by
  unfold hypsHoldK
  have hw1 : Nat.land (Nat.shiftRight (streamOf ws) 64) mask32 =
      (ws.getD 1 0#64).toNat % 2 ^ 32 := by
    have h64 : Nat.land (Nat.shiftRight (streamOf ws) (64 * 1)) mask64 =
        (ws.getD 1 0#64).toNat := by
      rw [streamOf_getD_eq ws 1 (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [land_mask32, show Nat.shiftRight (streamOf ws) 64 =
      Nat.shiftRight (streamOf ws) (64 * 1) from rfl]
    rw [land_mask64] at h64
    have hmod : (Nat.shiftRight (streamOf ws) (64 * 1)) % 2 ^ 32 =
        ((Nat.shiftRight (streamOf ws) (64 * 1)) % 2 ^ 64) % 2 ^ 32 := by
      have hd : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
      exact (Nat.mod_mod_of_dvd _ hd).symm
    rw [hmod, h64]
  rw [hw1]
  exact hypsLoopK_streamOf_eq ctx ws _ 2 hdec

/-! ## 4. Algebraic Soundness of Farkas Certificates (`farkas_unsat_sound`) -/

/-- Total coefficient of variable `v` in a list of terms. -/
def termsCoeff (ts : List LinTerm) (v : Nat) : Int :=
  match ts with
  | [] => 0
  | t :: rest => (if t.var = v then t.coeff else 0) + termsCoeff rest v

/-- Weighted sum of variable `v`'s coefficients across hypotheses and weights. -/
def weightedCoeff : List LinHyp → List Int → Nat → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | h :: hs, w :: ws, v => w * termsCoeff h.terms v + weightedCoeff hs ws v

/-- Weighted sum of hypothesis denotations over `[IntModule α]`. -/
def weightedDenote {α : Type} [IntModule α] (ctx : Context α) :
    List LinHyp → List Int → α
  | [], _ => 0
  | _, [] => 0
  | h :: hs, w :: ws => w • denoteTerms ctx h.terms + weightedDenote ctx hs ws

/-- Finite sum of `f v` for `v = 0 .. n - 1`. -/
def sumRange {α : Type} [IntModule α] (f : Nat → α) : Nat → α
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_add {α : Type} [IntModule α] (f g : Nat → α) :
    ∀ n, sumRange (fun v => f v + g v) n = sumRange f n + sumRange g n
  | 0 => by simp [sumRange, AddCommMonoid.add_zero]
  | n + 1 => by
    simp only [sumRange, sumRange_add f g n]
    rw [AddCommMonoid.add_assoc, AddCommMonoid.add_assoc]
    congr 1
    rw [← AddCommMonoid.add_assoc (sumRange g n), AddCommMonoid.add_comm (sumRange g n) (f n),
      AddCommMonoid.add_assoc]

private theorem sumRange_zsmul {α : Type} [IntModule α] (w : Int) (f : Nat → α) :
    ∀ n, sumRange (fun v => w • f v) n = w • sumRange f n
  | 0 => by simp [sumRange, IntModule.zsmul_zero]
  | n + 1 => by
    simp only [sumRange, sumRange_zsmul w f n, IntModule.zsmul_add]

private theorem sumRange_zero {α : Type} [IntModule α] (f : Nat → α) :
    ∀ n, (∀ v < n, f v = 0) → sumRange f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange, h n (Nat.lt_succ_self n), AddCommMonoid.add_zero]
    exact sumRange_zero f n (fun v hv => h v (Nat.lt_succ_of_lt hv))

private theorem sumRange_single {α : Type} [IntModule α] (v0 : Nat) (x : α) :
    ∀ n, v0 < n → sumRange (fun v => if v0 = v then x else 0) n = x
  | 0, h => by omega
  | n + 1, h => by
    by_cases heq : v0 = n
    · subst heq
      simp only [sumRange, ↓reduceIte]
      rw [sumRange_zero _ _ (fun v hv => by simp [Nat.ne_of_gt hv]), AddCommMonoid.zero_add]
    · have hlt : v0 < n := by omega
      simp only [sumRange, heq, ↓reduceIte, AddCommMonoid.add_zero]
      exact sumRange_single v0 x n hlt

private theorem denoteTerms_eq_sumRange {α : Type} [IntModule α] (ctx : Context α)
    (nVars : Nat) :
    ∀ ts : List LinTerm, (∀ t ∈ ts, t.var < nVars) →
      denoteTerms ctx ts = sumRange (fun v => termsCoeff ts v • ctx.get v) nVars
  | [], _ => by
    simp only [denoteTerms, termsCoeff, IntModule.zero_zsmul]
    exact (sumRange_zero _ nVars (fun _ _ => rfl)).symm
  | t :: ts, hlt => by
    simp only [denoteTerms, termsCoeff]
    have ht : t.var < nVars := hlt t (List.mem_cons_self)
    have hts : ∀ t' ∈ ts, t'.var < nVars := fun t' hm => hlt t' (List.mem_cons_of_mem _ hm)
    rw [denoteTerms_eq_sumRange ctx nVars ts hts]
    have hfun : (fun v => ((if t.var = v then t.coeff else 0) + termsCoeff ts v) • ctx.get v) =
        (fun v =>
          (if t.var = v then t.coeff • ctx.get v else 0) + termsCoeff ts v • ctx.get v) := by
      funext v
      rw [IntModule.add_zsmul]
      split <;> simp [IntModule.zero_zsmul]
    rw [hfun, sumRange_add]
    have hsingle : sumRange (fun v => if t.var = v then t.coeff • ctx.get v else 0) nVars =
        t.coeff • ctx.get t.var := by
      have hfun2 : (fun v => if t.var = v then t.coeff • ctx.get v else 0) =
          (fun v => if t.var = v then t.coeff • ctx.get t.var else 0) := by
        funext v; split
        · rename_i heq; rw [heq]
        · rfl
      rw [hfun2]
      exact sumRange_single t.var (t.coeff • ctx.get t.var) nVars ht
    rw [hsingle]

private theorem weightedDenote_eq_sumRange {α : Type} [IntModule α] (ctx : Context α)
    (nVars : Nat) :
    ∀ (hs : List LinHyp) (ws : List Int),
      hs.length = ws.length →
      (∀ h ∈ hs, ∀ t ∈ h.terms, t.var < nVars) →
      weightedDenote ctx hs ws =
        sumRange (fun v => weightedCoeff hs ws v • ctx.get v) nVars
  | [], [], _, _ => by
    simp only [weightedDenote, weightedCoeff, IntModule.zero_zsmul]
    exact (sumRange_zero _ nVars (fun _ _ => rfl)).symm
  | h :: hs, w :: ws, hlen, hvars => by
    simp only [weightedDenote, weightedCoeff]
    have h1 := hvars h List.mem_cons_self
    have h2 : ∀ h' ∈ hs, ∀ t ∈ h'.terms, t.var < nVars :=
      fun h' hm => hvars h' (List.mem_cons_of_mem _ hm)
    rw [denoteTerms_eq_sumRange ctx nVars h.terms h1,
      weightedDenote_eq_sumRange ctx nVars hs ws (by simpa using hlen) h2]
    have hfun : (fun v => (w * termsCoeff h.terms v + weightedCoeff hs ws v) • ctx.get v) =
        (fun v => w • (termsCoeff h.terms v • ctx.get v) +
          weightedCoeff hs ws v • ctx.get v) := by
      funext v
      rw [IntModule.add_zsmul, IntModule.mul_zsmul]
    rw [hfun, sumRange_add, sumRange_zsmul]

private theorem add_lt_add_of_le_of_lt' {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    {a b c d : α} (hab : a ≤ b) (hcd : c < d) : a + c < b + d :=
  Preorder.lt_of_le_of_lt (OrderedAdd.add_le_left hab c) (OrderedAdd.add_lt_right b hcd)

private theorem add_lt_add_of_lt_of_le' {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    {a b c d : α} (hab : a < b) (hcd : c ≤ d) : a + c < b + d :=
  Preorder.lt_of_lt_of_le (OrderedAdd.add_lt_left hab c) (OrderedAdd.add_le_right b hcd)

private theorem weightedDenote_le_zero {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (ctx : Context α) :
    ∀ (hs : List LinHyp) (ws : List Int),
      hs.length = ws.length →
      hypsHold ctx hs →
      (∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0) →
      weightedDenote ctx hs ws ≤ 0
  | [], [], _, _, _ => Std.IsPreorder.le_refl 0
  | h :: hs, w :: ws, hlen, ⟨hh, hrest⟩, hnn => by
    simp only [weightedDenote]
    have hstep : w • denoteTerms ctx h.terms ≤ 0 := by
      unfold LinHyp.holds at hh
      cases hk : h.kind
      · rw [hk] at hh
        have hw : 0 ≤ w := hnn 0 (Nat.zero_lt_succ _) (by simp [hk])
        exact OrderedAdd.zsmul_nonpos hw hh
      · rw [hk] at hh
        have hw : 0 ≤ w := hnn 0 (Nat.zero_lt_succ _) (by simp [hk])
        exact OrderedAdd.zsmul_nonpos hw (Preorder.le_of_lt hh)
      · rw [hk] at hh
        rw [hh, IntModule.zsmul_zero]
        exact Std.IsPreorder.le_refl 0
    have htail : weightedDenote ctx hs ws ≤ 0 :=
      weightedDenote_le_zero ctx hs ws (by simpa using hlen) hrest (fun i hi hne =>
        hnn (i + 1) (Nat.succ_lt_succ hi) hne)
    have hadd := OrderedAdd.add_le_add hstep htail
    rw [AddCommMonoid.add_zero] at hadd
    exact hadd

private theorem weightedDenote_lt_zero {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (ctx : Context α) :
    ∀ (hs : List LinHyp) (ws : List Int),
      hs.length = ws.length →
      hypsHold ctx hs →
      (∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0) →
      (∃ i, ∃ (hi : i < hs.length), (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0) →
      weightedDenote ctx hs ws < 0
  | [], [], _, _, _, ⟨_, hi, _, _⟩ => absurd hi (Nat.not_lt_zero _)
  | h :: hs, w :: ws, hlen, ⟨hh, hrest⟩, hnn, ⟨idx, hidx, hkind, hpos⟩ => by
    simp only [weightedDenote]
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero, List.getD_cons_zero] at hkind hpos
      unfold LinHyp.holds at hh; rw [hkind] at hh
      have h1 : w • denoteTerms ctx h.terms < 0 := (OrderedAdd.zsmul_neg_iff w hh).mpr hpos
      have h2 : weightedDenote ctx hs ws ≤ 0 :=
        weightedDenote_le_zero ctx hs ws (by simpa using hlen) hrest
          (fun i hi hne => hnn (i + 1) (Nat.succ_lt_succ hi) hne)
      have hadd := add_lt_add_of_lt_of_le' h1 h2
      rw [AddCommMonoid.add_zero] at hadd
      exact hadd
    | succ i =>
      simp only [List.getElem_cons_succ, List.getD_cons_succ] at hkind hpos
      have h1 : w • denoteTerms ctx h.terms ≤ 0 := by
        unfold LinHyp.holds at hh
        cases hk : h.kind
        · rw [hk] at hh
          exact OrderedAdd.zsmul_nonpos (hnn 0 (Nat.zero_lt_succ _) (by simp [hk])) hh
        · rw [hk] at hh
          exact OrderedAdd.zsmul_nonpos (hnn 0 (Nat.zero_lt_succ _) (by simp [hk]))
            (Preorder.le_of_lt hh)
        · rw [hk] at hh; rw [hh, IntModule.zsmul_zero]; exact Std.IsPreorder.le_refl 0
      have h2 : weightedDenote ctx hs ws < 0 :=
        weightedDenote_lt_zero ctx hs ws (by simpa using hlen) hrest
          (fun j hj hne => hnn (j + 1) (Nat.succ_lt_succ hj) hne)
          ⟨i, Nat.lt_of_succ_lt_succ hidx, hkind, hpos⟩
      have hadd := add_lt_add_of_le_of_lt' h1 h2
      rw [AddCommMonoid.add_zero] at hadd
      exact hadd

/-- **Core algebraic soundness of a Farkas refutation certificate** over any ordered `IntModule`. -/
theorem farkas_unsat_sound {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (ctx : Context α) (nVars : Nat) (hs : List LinHyp) (ws : List Int)
    (hlen : hs.length = ws.length)
    (hvars : ∀ h ∈ hs, ∀ t ∈ h.terms, t.var < nVars)
    (hnn : ∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0)
    (hstrict : ∃ i, ∃ (hi : i < hs.length), (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0)
    (hzero : ∀ v < nVars, weightedCoeff hs ws v = 0)
    (hhyps : hypsHold ctx hs) : False := by
  have hlt := weightedDenote_lt_zero ctx hs ws hlen hhyps hnn hstrict
  rw [weightedDenote_eq_sumRange ctx nVars hs ws hlen hvars] at hlt
  have hz : sumRange (fun v => weightedCoeff hs ws v • ctx.get v) nVars = 0 :=
    sumRange_zero _ nVars (fun v hv => by rw [hzero v hv, IntModule.zero_zsmul])
  rw [hz] at hlt
  exact Preorder.lt_irrefl 0 hlt

/-! ## 5. `ORD1` Kernel-Fast Denotation (`orderHypsHoldK`) & Bellman-Ford Soundness -/

/-- A single difference-logic edge `x_u ≤ x_v + Int.cast k`. -/
structure OrdEdge where
  u : Nat
  v : Nat
  k : Int
  deriving DecidableEq, Repr

/-- Decode `nEdges` 16-byte edge records starting at word offset `off` in `ws`. -/
def decodeEdges (ws : List (BitVec 64)) (off : Nat) : Nat → List OrdEdge
  | 0 => []
  | n + 1 =>
    let uv := (ws.getD off 0#64).toNat
    let k := (ws.getD (off + 1) 0#64).toInt
    ⟨uv % 2 ^ 32, uv / 2 ^ 32, k⟩ :: decodeEdges ws (off + 2) n

/-- Kernel-fast conjunction of `nEdges` difference constraints `x_u ≤ x_v + Int.cast k`. -/
noncomputable def orderLoopK {α : Type} [LE α] [Ring α]
    (ctx : Context α) (nEdges : Nat) : Nat → Prop :=
  Nat.rec (fun _ => True)
    (fun _ ih s =>
      let uv := Nat.land s mask64
      let u := Nat.land uv mask32
      let v := Nat.shiftRight uv 32
      let k := coefK (Nat.land (Nat.shiftRight s 64) mask64)
      ctx.get u ≤ ctx.get v + @Int.cast α Ring.intCast k ∧ ih (Nat.shiftRight s 128))
    nEdges

/-- Top-level kernel-fast denotation of all constraints in an `ORD1` `prob.n` literal. -/
noncomputable def orderHypsHoldK {α : Type} [LE α] [Ring α]
    (ctx : Context α) (probN : Nat) : Prop :=
  orderLoopK ctx (Nat.land (Nat.shiftRight probN 64) mask64) (Nat.shiftRight probN 128)

/-- Semantic conjunction of decoded `OrdEdge`s. -/
def orderHypsHold {α : Type} [LE α] [Ring α] (ctx : Context α) : List OrdEdge → Prop
  | [] => True
  | e :: es => ctx.get e.u ≤ ctx.get e.v + @Int.cast α Ring.intCast e.k ∧ orderHypsHold ctx es

theorem orderHypsHold_mem {α : Type} [LE α] [Ring α] (ctx : Context α) :
    ∀ {es : List OrdEdge}, orderHypsHold ctx es →
      ∀ e ∈ es, ctx.get e.u ≤ ctx.get e.v + @Int.cast α Ring.intCast e.k
  | [], _, _, h => by cases h
  | _ :: es, ⟨h1, h2⟩, e, hm => by
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h1
    · exact orderHypsHold_mem ctx h2 e hm'

theorem orderLoopK_streamOf_eq {α : Type} [LE α] [Ring α] (ctx : Context α)
    (ws : List (BitVec 64)) :
    ∀ (nEdges off : Nat), off + 2 * nEdges ≤ ws.length →
      orderLoopK ctx nEdges (Nat.shiftRight (streamOf ws) (64 * off)) =
        orderHypsHold ctx (decodeEdges ws off nEdges)
  | 0, _, _ => rfl
  | n + 1, off, hle => by
    show (let uv := Nat.land (Nat.shiftRight (streamOf ws) (64 * off)) mask64
          let u := Nat.land uv mask32
          let v := Nat.shiftRight uv 32
          let k := coefK (Nat.land (Nat.shiftRight (Nat.shiftRight (streamOf ws) (64 * off)) 64)
            mask64)
          ctx.get u ≤ ctx.get v + @Int.cast α Ring.intCast k ∧
            orderLoopK ctx n (Nat.shiftRight (Nat.shiftRight (streamOf ws) (64 * off)) 128)) = _
    dsimp only
    have huv : Nat.land (Nat.shiftRight (streamOf ws) (64 * off)) mask64 =
        (ws.getD off 0#64).toNat := by
      rw [streamOf_getD_eq ws off (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hk : Nat.land (Nat.shiftRight (Nat.shiftRight (streamOf ws) (64 * off)) 64) mask64 =
        (ws.getD (off + 1) 0#64).toNat := by
      rw [shiftRight_add_eq, show 64 * off + 64 = 64 * (off + 1) by omega]
      rw [streamOf_getD_eq ws (off + 1) (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hrest : Nat.shiftRight (Nat.shiftRight (streamOf ws) (64 * off)) 128 =
        Nat.shiftRight (streamOf ws) (64 * (off + 2)) := by
      rw [shiftRight_add_eq, show 64 * off + 128 = 64 * (off + 2) by omega]
    have hshr : Nat.shiftRight (ws.getD off 0#64).toNat 32 = (ws.getD off 0#64).toNat / 2 ^ 32 := by
      change (ws.getD off 0#64).toNat >>> 32 = _
      rw [Nat.shiftRight_eq_div_pow]
    rw [huv, hk, hrest, land_mask32, hshr, coefK_eq_toInt,
      orderLoopK_streamOf_eq ctx ws n (off + 2) (by omega)]
    rfl

theorem orderHypsHoldK_streamOf_eq {α : Type} [LE α] [Ring α]
    (ctx : Context α) (ws : List (BitVec 64))
    (hlen : 2 + 2 * (ws.getD 1 0#64).toNat ≤ ws.length) :
    orderHypsHoldK ctx (streamOf ws) =
      orderHypsHold ctx (decodeEdges ws 2 (ws.getD 1 0#64).toNat) := by
  unfold orderHypsHoldK
  have hw1 : Nat.land (Nat.shiftRight (streamOf ws) 64) mask64 = (ws.getD 1 0#64).toNat := by
    rw [show Nat.shiftRight (streamOf ws) 64 = Nat.shiftRight (streamOf ws) (64 * 1) from rfl,
      streamOf_getD_eq ws 1 (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hw1]
  exact orderLoopK_streamOf_eq ctx ws (ws.getD 1 0#64).toNat 2 hlen

/-! ## 6. Direct Bellman-Ford Negative-Cycle Soundness (`bellman_ford_unsat_sound`) -/

/-- A directed walk of length `len` edges starting at `start`, ending at `finish`, of weight `w`. -/
inductive Walk (edges : List OrdEdge) : Nat → Nat → Nat → Int → Type where
  | nil (u : Nat) : Walk edges u u 0 0
  | cons {u v t len : Nat} {k w : Int} (he : ⟨u, v, k⟩ ∈ edges)
      (hrest : Walk edges v t len w) : Walk edges u t (len + 1) (k + w)

/-- Concatenate two walks. -/
noncomputable def walk_append {edges : List OrdEdge} {u v t l1 l2 : Nat} {w1 w2 : Int}
    (h1 : Walk edges u v l1 w1) (h2 : Walk edges v t l2 w2) :
    Walk edges u t (l1 + l2) (w1 + w2) := by
  induction h1 with
  | nil _ =>
    simpa using h2
  | @cons u' v' _ l1' k w' he _ ih =>
    have h := Walk.cons he (ih h2)
    rw [show l1' + 1 + l2 = (l1' + l2) + 1 by omega, Int.add_assoc]
    exact h

/-- Telescoping a walk into a single inequality over any ordered ring (`Init.Grind.Order`). -/
theorem walk_denote_le {α : Type} [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsPreorder α]
    [Ring α] [OrderedRing α] (ctx : Context α) {edges : List OrdEdge}
    (hhyps : orderHypsHold ctx edges) {u t len : Nat} {w : Int}
    (hw : Walk edges u t len w) :
    ctx.get u ≤ ctx.get t + @Int.cast α Ring.intCast w := by
  induction hw with
  | nil u =>
    rw [Ring.intCast_zero, Semiring.add_zero]
    exact Std.IsPreorder.le_refl _
  | @cons u v t len k w' he _ ih =>
    have h1 := orderHypsHold_mem ctx hhyps ⟨u, v, k⟩ he
    exact Lean.Grind.Order.le_trans_k (k + w') h1 ih (by simp [Int.add_comm])

/-- No negative cycle exists when all difference constraints hold. -/
theorem walk_cycle_nonneg {α : Type} [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsPreorder α]
    [Ring α] [OrderedRing α] (ctx : Context α) {edges : List OrdEdge}
    (hhyps : orderHypsHold ctx edges) {u len : Nat} {w : Int}
    (hc : Walk edges u u len w) : 0 ≤ w := by
  by_cases hneg : w < 0
  · exfalso
    have hblt : w.blt' 0 = true := by
      cases w with
      | ofNat m => exact absurd hneg (by simp)
      | negSucc _ => rfl
    exact Lean.Grind.Order.le_unsat_k hblt (walk_denote_le ctx hhyps hc)
  · omega

/-- List of vertices visited by a walk (length `len + 1`). -/
def walkVerts : ∀ {edges u t len w}, Walk edges u t len w → List Nat
  | _, u, _, _, _, .nil _ => [u]
  | _, u, _, _, _, .cons _ rest => u :: walkVerts rest

theorem walkVerts_length {edges u t len w} (p : Walk edges u t len w) :
    (walkVerts p).length = len + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkVerts, ih]

theorem walkVerts_lt {edges : List OrdEdge} (nVars : Nat)
    (hvalid : ∀ e ∈ edges, e.u < nVars ∧ e.v < nVars) :
    ∀ {u t len w} (p : Walk edges u t len w), u < nVars → ∀ x ∈ walkVerts p, x < nVars
  | _, _, _, _, .nil _, hu, x, hx => by simp [walkVerts] at hx; subst hx; exact hu
  | _, _, _, _, .cons he rest, hu, x, hx => by
    simp only [walkVerts, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hu
    · exact walkVerts_lt nVars hvalid rest (hvalid _ he).2 x hx'

/-- Pigeonhole principle on a list of naturals `< n` of length `> n`: some element repeats. -/
private theorem exists_dup_of_lt {n : Nat} :
    ∀ (l : List Nat), n < l.length → (∀ x ∈ l, x < n) →
      ∃ x l1 l2 l3, l = l1 ++ x :: l2 ++ x :: l3 := by
  induction n with
  | zero =>
    intro l hl hlt
    cases l with
    | nil => simp at hl
    | cons a _ => have := hlt a List.mem_cons_self; omega
  | succ n ih =>
    intro l hl hlt
    by_cases hmem : n ∈ l
    · obtain ⟨l1, r1, rfl⟩ := List.append_of_mem hmem
      by_cases hmem2 : n ∈ r1
      · obtain ⟨l2, l3, rfl⟩ := List.append_of_mem hmem2
        exact ⟨n, l1, l2, l3, by simp [List.append_assoc]⟩
      · by_cases hmem1 : n ∈ l1
        · obtain ⟨a, b, rfl⟩ := List.append_of_mem hmem1
          exact ⟨n, a, b, r1, by simp [List.append_assoc]⟩
        · have hlen' : n < (l1 ++ r1).length := by simp at hl ⊢; omega
          have hlt' : ∀ x ∈ l1 ++ r1, x < n := by
            intro x hx
            have hxn : x ≠ n := by
              intro heq; subst heq
              rcases List.mem_append.mp hx with h1 | h2
              · exact hmem1 h1
              · exact hmem2 h2
            have hxs : x < n + 1 := hlt x (by
              rcases List.mem_append.mp hx with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
            omega
          obtain ⟨x, a, b, c, heq⟩ := ih (l1 ++ r1) hlen' hlt'
          have heq0 : l1 ++ r1 = a ++ (x :: (b ++ (x :: c))) := by
            simpa [List.append_assoc] using heq
          by_cases h1 : l1.length ≤ a.length
          · have hdrop : r1 = a.drop l1.length ++ (x :: (b ++ (x :: c))) := by
              have := congrArg (List.drop l1.length) heq0
              rw [List.drop_left, List.drop_append,
                show l1.length - a.length = 0 by omega, List.drop_zero] at this
              exact this
            refine ⟨x, l1 ++ n :: a.drop l1.length, b, c, ?_⟩
            rw [hdrop]; simp [List.append_assoc]
          · by_cases h2 : l1.length ≤ a.length + 1 + b.length
            · have heq' : l1 ++ r1 = (a ++ [x]) ++ (b ++ (x :: c)) := by
                simpa [List.append_assoc] using heq0
              have hlenax : (a ++ [x]).length = a.length + 1 := by simp
              have htake' : l1 = (a ++ [x]) ++ b.take (l1.length - (a.length + 1)) := by
                have := congrArg (List.take l1.length) heq'
                rw [List.take_left, List.take_append, hlenax,
                  List.take_of_length_le (by rw [hlenax]; omega), List.take_append,
                  show l1.length - (a.length + 1) - b.length = 0 by omega,
                  List.take_zero, List.append_nil] at this
                exact this
              have hdrop' : r1 = b.drop (l1.length - (a.length + 1)) ++ (x :: c) := by
                have := congrArg (List.drop l1.length) heq'
                rw [List.drop_left, List.drop_append, hlenax,
                  List.drop_eq_nil_of_le (by rw [hlenax]; omega), List.nil_append,
                  List.drop_append,
                  show l1.length - (a.length + 1) - b.length = 0 by omega, List.drop_zero] at this
                exact this
              let k := l1.length - (a.length + 1)
              refine ⟨x, a, b.take k ++ n :: b.drop k, c, ?_⟩
              have htk : l1 = (a ++ [x]) ++ b.take k := htake'
              have hdr : r1 = b.drop k ++ (x :: c) := hdrop'
              rw [htk, hdr]; simp [List.append_assoc]
            · have heq' : l1 ++ r1 = (a ++ x :: b ++ [x]) ++ c := by
                simpa [List.append_assoc] using heq0
              have hlenp : (a ++ x :: b ++ [x]).length = a.length + b.length + 2 := by
                simp; omega
              have htake' : l1 = (a ++ x :: b ++ [x]) ++
                  c.take (l1.length - (a.length + b.length + 2)) := by
                have := congrArg (List.take l1.length) heq'
                rw [List.take_left, List.take_append, hlenp,
                  List.take_of_length_le (by rw [hlenp]; omega)] at this
                exact this
              let k := l1.length - (a.length + b.length + 2)
              refine ⟨x, a, b, c.take k ++ n :: r1, ?_⟩
              have htk : l1 = (a ++ x :: b ++ [x]) ++ c.take k := htake'
              rw [htk]; simp [List.append_assoc]
    · exact ih l (by omega) (fun x hx => by
        have hlt1 := hlt x hx
        have hne : x ≠ n := fun heq => hmem (heq ▸ hx)
        omega)

private theorem walkVerts_cast {edges : List OrdEdge} {u t l1 l2 : Nat} {w : Int}
    (h : l1 = l2) (p : Walk edges u t l1 w) : walkVerts (h ▸ p) = walkVerts p := by
  cases h; rfl

/-- Split a walk at any vertex index `k ≤ len` into prefix walk and suffix walk. -/
private theorem walk_split_at {edges : List OrdEdge} :
    ∀ {u t len w} (p : Walk edges u t len w) (k : Nat) (hk : k ≤ len),
      ∃ (mid : Nat) (w1 w2 : Int),
        w1 + w2 = w ∧
        ∃ (p1 : Walk edges u mid k w1) (p2 : Walk edges mid t (len - k) w2),
          walkVerts p = (walkVerts p1).take k ++ walkVerts p2 ∧
          mid = (walkVerts p)[k]'(by rw [walkVerts_length]; exact Nat.lt_succ_of_le hk)
  | _, _, _, _, .nil u, 0, _ =>
    ⟨u, 0, 0, rfl, .nil u, .nil u, rfl, rfl⟩
  | _, _, _, _, .nil _, _ + 1, hk => absurd hk (Nat.not_succ_le_zero _)
  | _, _, _, _, .cons he rest, 0, _ =>
    ⟨_, 0, _, by simp, .nil _, .cons he rest, rfl, rfl⟩
  | _, _, _, _, .cons he rest, k + 1, hk => by
    obtain ⟨mid, w1, w2, hw, p1, p2, hv, hmid⟩ :=
      walk_split_at rest k (Nat.le_of_succ_le_succ hk)
    refine ⟨mid, _ + w1, w2, by omega, .cons he p1, (Nat.succ_sub_succ _ _).symm ▸ p2, ?_, ?_⟩
    · simp only [walkVerts, List.take_succ_cons, List.cons_append, walkVerts_cast, hv]
    · simp only [walkVerts, List.getElem_cons_succ]; exact hmid

/-- Any walk of length `≥ nVars` contains a non-empty cycle and can be strictly shortened without
increasing weight when all constraints hold. -/
theorem walk_shorten_of_ge {α : Type} [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsPreorder α]
    [Ring α] [OrderedRing α] (ctx : Context α) {edges : List OrdEdge} {nVars : Nat}
    (hvalid : ∀ e ∈ edges, e.u < nVars ∧ e.v < nVars)
    (hhyps : orderHypsHold ctx edges) :
    ∀ (len : Nat) {u t : Nat} {w : Int},
      u < nVars → Walk edges u t len w →
      ∃ t' len' w', len' < nVars ∧ w' ≤ w ∧ Nonempty (Walk edges u t' len' w') := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro u t w hu p
    by_cases hlt : len < nVars
    · exact ⟨t, len, w, hlt, Int.le_refl w, ⟨p⟩⟩
    · have hlen : nVars < (walkVerts p).length := by rw [walkVerts_length]; omega
      obtain ⟨x, l1, l2, l3, hv⟩ :=
        exists_dup_of_lt (walkVerts p) hlen (walkVerts_lt nVars hvalid p hu)
      have hv0 : walkVerts p = l1 ++ (x :: (l2 ++ (x :: l3))) := by
        simpa [List.append_assoc] using hv
      have hi_le : l1.length ≤ len := by
        have := congrArg List.length hv0; rw [walkVerts_length] at this; simp at this; omega
      have hj_le : l1.length + 1 + l2.length ≤ len := by
        have := congrArg List.length hv0; rw [walkVerts_length] at this; simp at this; omega
      obtain ⟨mid1, w1, w23, hw1, p1, p23, hv1, hmid1⟩ := walk_split_at p l1.length hi_le
      have hmid1_eq : mid1 = x := by
        rw [hmid1]; simp [hv0]
      have hsub_le : l2.length + 1 ≤ len - l1.length := by omega
      obtain ⟨mid2, wc, w3, hw2, pc, p3, _, hmid2⟩ :=
        walk_split_at p23 (l2.length + 1) hsub_le
      have hv23 : walkVerts p23 = x :: (l2 ++ (x :: l3)) := by
        have htake1 : ((walkVerts p1).take l1.length).length = l1.length := by
          rw [List.length_take, walkVerts_length]; omega
        have hd := congrArg (List.drop l1.length) hv1
        rw [hv0, List.drop_left, List.drop_append, htake1, Nat.sub_self, List.drop_zero,
          List.drop_eq_nil_of_le (by rw [htake1]; exact Nat.le_refl _), List.nil_append] at hd
        exact hd.symm
      have hmid2_eq : mid2 = x := by
        rw [hmid2]; simp [hv23]
      have pc' : Walk edges x x (l2.length + 1) wc := by
        rw [hmid1_eq, hmid2_eq] at pc; exact pc
      have hcyc_nn : 0 ≤ wc := walk_cycle_nonneg ctx hhyps pc'
      have p1' : Walk edges u x l1.length w1 := hmid1_eq ▸ p1
      have p3' : Walk edges x t (len - l1.length - (l2.length + 1)) w3 := hmid2_eq ▸ p3
      have hshort := walk_append p1' p3'
      have hlen_lt : l1.length + (len - l1.length - (l2.length + 1)) < len := by omega
      obtain ⟨t', len', w', hlt', hw', p'⟩ := ih _ hlen_lt hu hshort
      exact ⟨t', len', w', hlt', by omega, p'⟩

/-- **Core Bellman-Ford Negative-Cycle Soundness Theorem (`<= std3`):**
If after `nVars - 1` relaxation passes `dist` upper-bounds every walk of length `< nVars` from
each vertex `u`, AND some edge `(u, v, k)` relaxes against a valid walk weight `dv` at `v`
(`dv + k < du ≤ dist[u]`), then `orderHypsHold ctx edges` implies `False`! -/
theorem bellman_ford_unsat_sound {α : Type} [LE α] [LT α] [Std.LawfulOrderLT α]
    [Std.IsPreorder α] [Ring α] [OrderedRing α]
    (ctx : Context α) (nVars : Nat) (edges : List OrdEdge) (dist : List Int)
    (hvalid : ∀ e ∈ edges, e.u < nVars ∧ e.v < nVars)
    (hbound : ∀ u < nVars, ∀ t len w, len < nVars → Nonempty (Walk edges u t len w) →
      dist.getD u 0 ≤ w)
    (hneg : ∃ e ∈ edges, ∃ t len dv du,
      Nonempty (Walk edges e.v t len dv) ∧ du ≤ dist.getD e.u 0 ∧ dv + e.k < du)
    (hhyps : orderHypsHold ctx edges) : False := by
  obtain ⟨e, he, t, len, dv, du, ⟨hwalk⟩, hdu, hlt⟩ := hneg
  have hu : e.u < nVars := (hvalid e he).1
  have hwalk' : Walk edges e.u t (len + 1) (e.k + dv) := .cons he hwalk
  obtain ⟨t', len', w', hlen', hw', p'⟩ := walk_shorten_of_ge ctx hvalid hhyps (len + 1) hu hwalk'
  have hb := hbound e.u hu t' len' w' hlen' p'
  omega

/-! ## 7. Pure Encoders for Wire Formats (`LFK1` and `ORD1`) -/

/-- Encode a list of `BitVec 64` words to little-endian `ByteArray`. -/
def encodeWords64 (ws : Array UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (8 * ws.size)
  for w in ws do
    for i in [0:8] do
      out := out.push (UInt8.ofNat ((w >>> (UInt64.ofNat (8 * i))).toNat % 256))
  return out

/-- Encode an `Int` (`-2^63 ≤ c < 2^63`) as two's-complement `UInt64`. -/
def intToU64 (c : Int) : UInt64 :=
  UInt64.ofBitVec (BitVec.ofInt 64 c)

/-- Encode an `LFK1` problem buffer from `nVars` and `List LinHyp`. -/
def encodeLfkProb (nVars : Nat) (hyps : List LinHyp) : ByteArray := Id.run do
  let mut totTerms : Nat := 0
  for h in hyps do
    totTerms := totTerms + h.terms.length
  let mut ws : Array UInt64 := Array.mkEmpty (2 + hyps.length + 2 * totTerms)
  ws := ws.push (UInt64.ofNat lfkMagic ||| (UInt64.ofNat nVars <<< 32))
  ws := ws.push (UInt64.ofNat hyps.length ||| (UInt64.ofNat totTerms <<< 32))
  for h in hyps do
    let tag : Nat := match h.kind with | .le => 0 | .lt => 1 | .eq => 2
    ws := ws.push (UInt64.ofNat tag ||| (UInt64.ofNat h.terms.length <<< 8))
    for t in h.terms do
      ws := ws.push (UInt64.ofNat t.var)
      ws := ws.push (intToU64 t.coeff)
  return encodeWords64 ws

/-- Encode an `LFK1` Mode-0 (`i64` fast-path) Farkas certificate buffer. -/
def encodeLfkCertI64 (weights : List Int) : ByteArray := Id.run do
  let mut ws : Array UInt64 := Array.mkEmpty (2 + weights.length)
  ws := ws.push (UInt64.ofNat weights.length ||| ((1 : UInt64) <<< 32))
  ws := ws.push 0
  for w in weights do
    ws := ws.push (intToU64 w)
  return encodeWords64 ws

/-- Decompose a nonnegative `Nat` into little-endian 64-bit limbs. -/
def natToLimbs64 (n : Nat) : List UInt64 :=
  if n = 0 then []
  else UInt64.ofNat (n % 2 ^ 64) :: natToLimbs64 (n / 2 ^ 64)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by decide)

/-- Encode an `LFK1` Mode-1 (`LcnfC0BigNum` arbitrary-precision) Farkas certificate buffer. -/
def encodeLfkCertBig (weights : List Int) (maxLimbs : Nat := 0) : ByteArray := Id.run do
  let limbLists := weights.map fun w =>
    let neg : Nat := if w < 0 then 1 else 0
    let mag : Nat := w.natAbs
    (neg, natToLimbs64 mag)
  let mut mLimbs := if maxLimbs > 0 then maxLimbs else 1
  for (_, ls) in limbLists do
    if ls.length > mLimbs then mLimbs := ls.length
  let mut ws : Array UInt64 := #[
    UInt64.ofNat weights.length ||| (UInt64.ofNat mLimbs <<< 32),
    1
  ]
  for (neg, ls) in limbLists do
    ws := ws.push (UInt64.ofNat (neg + 2 * ls.length))
    for l in ls do
      ws := ws.push l
  return encodeWords64 ws

/-- Encode an `ORD1` difference-logic problem buffer from `nVars` and `List OrdEdge`. -/
def encodeOrderProb (nVars : Nat) (edges : List OrdEdge) : ByteArray := Id.run do
  let mut ws : Array UInt64 := Array.mkEmpty (2 + 2 * edges.length)
  ws := ws.push (UInt64.ofNat ordMagic ||| (UInt64.ofNat nVars <<< 32))
  ws := ws.push (UInt64.ofNat edges.length)
  for e in edges do
    ws := ws.push (UInt64.ofNat e.u ||| (UInt64.ofNat e.v <<< 32))
    ws := ws.push (intToU64 e.k)
  return encodeWords64 ws

end LeanQbe.T.Examples.GrindCheckers.Linarith
