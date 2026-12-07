/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.OptFlatLoadGatherCore
public import LeanQbe.T.PassFlatKit
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.OptUtilLemmas
public import LeanQbe.T.Trie
import LeanQbe.T.OpsLemmas

/-!
# Bit-Vector, Address, & Abstract-State Soundness (`OptFlatLoadGatherLemmas0`)

Helper invariants and single-step soundness lemmas for `LeanQbe.T.OptFlatLoadGather`:
- `loadVal_gather_bits`: byte-granular `loadVal` little-endian bit reconstruction.
- `EnvWf`, `EnvVal`, `EnvFEnv`, `BaseOffOk`, `resolveKey_good`, `stepBaseOff_good`.
- `TermsVal`, `GatherMapWf`, `GatherMapOk`, `computeLetGather_sound`, `matchGather_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace OptFlatLoadGather

open OptFlatPlanKit

public theorem ctxTypes_listGet? {α : Type} {f : α → Type} :
    {Γ : List α} → {vs : List ((a : α) × f a)} → CtxTypes Γ vs →
    ∀ {i : Nat} {a : α}, listGet? Γ i = some a →
    ∃ v : f a, listGet? vs i = some ⟨a, v⟩ ∧ i < vs.length
  | [], [], .nil, _, _, h => nomatch h
  | a :: _, ⟨_, v⟩ :: vs, .cons _, 0, _, h => by
    dsimp only [listGet?] at h; cases h
    exact ⟨v, rfl, Nat.zero_lt_succ _⟩
  | _ :: _, _ :: _, .cons hrest, i + 1, _, h => by
    obtain ⟨v, hg, hlt⟩ := ctxTypes_listGet? hrest h
    exact ⟨v, hg, Nat.succ_lt_succ hlt⟩

public theorem checkArg_eq_true_iff {Γ : List Ty} {t : Ty} {idx : Nat} :
    checkArg Γ t (.var idx) = true ↔ listGet? Γ idx = some t := by
  dsimp only [checkArg]
  cases h : listGet? Γ idx with
  | none => simp
  | some t' =>
    cases hdec : tyDecEq t' t with
    | isFalse hne => simp [hdec]; exact hne
    | isTrue heq => subst heq; simp [hdec]

/-! ## 1. BitVec & `loadVal` Little-Endian Byte-Gather Lemmas -/

private theorem nat_div2_and {a b : Nat} (h : a &&& b = 0) : (a / 2) &&& (b / 2) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have h1 : (a &&& b).testBit (i + 1) = false := by rw [h]; simp
  rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at h1
  simpa using h1

private theorem nat_or_div2 (a b : Nat) : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.testBit_succ, Nat.testBit_or, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]

private theorem nat_or_mod2 (a b : Nat) : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
  have hlt1 : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hlt2 : (a % 2) ||| (b % 2) < 2 :=
    Nat.or_lt_two_pow (n := 1) (Nat.mod_lt a (by decide)) (Nat.mod_lt b (by decide))
  have htb : ((a ||| b) % 2).testBit 0 = ((a % 2) ||| (b % 2)).testBit 0 := by
    simp [Nat.testBit_zero]
  have ha := Nat.mod_two_eq_zero_or_one a
  have hb := Nat.mod_two_eq_zero_or_one b
  have hc := Nat.mod_two_eq_zero_or_one (a ||| b)
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    simp_all [Nat.testBit_zero]

private theorem nat_add_eq_or_of_and_zero :
    ∀ (a b : Nat), a &&& b = 0 → a + b = a ||| b
  | 0, b, _ => by simp
  | a, 0, _ => by simp
  | a + 1, b + 1, hand => by
    have hbit0 : ((a + 1) &&& (b + 1)).testBit 0 = false := by rw [hand]; simp
    rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at hbit0
    have hmod_or : (a + 1) % 2 + (b + 1) % 2 = ((a + 1) % 2) ||| ((b + 1) % 2) := by
      rcases Nat.mod_two_eq_zero_or_one (a + 1) with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one (b + 1) with h2 | h2 <;> simp_all
    have ih := nat_add_eq_or_of_and_zero ((a + 1) / 2) ((b + 1) / 2) (nat_div2_and hand)
    have hdiv_or := nat_or_div2 (a + 1) (b + 1)
    have hmod_or2 := nat_or_mod2 (a + 1) (b + 1)
    omega
termination_by a b => a + b

private theorem add_eq_or_of_getLsbD_disjoint {n : Nat} (a b : BitVec n)
    (hdisj : ∀ i, i < n → !(a.getLsbD i && b.getLsbD i) = true) :
    a + b = a ||| b := by
  have hand : a &&& b = 0#n := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    have hd := hdisj i hi
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  have hnat : a.toNat &&& b.toNat = 0 := by
    have := congrArg BitVec.toNat hand
    simpa [BitVec.toNat_and] using this
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_or, nat_add_eq_or_of_and_zero _ _ hnat,
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.isLt b.isLt)]

private theorem bv_ofNat_cons_shl8 {w : Nat} (n : Nat) (b : UInt8) :
    BitVec.ofNat w (n * 256 + b.toNat) =
      BitVec.ofNat w b.toNat ||| (BitVec.ofNat w n <<< 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and]
  by_cases hi8 : i < 8
  · have hge : ¬ 8 ≤ i := by omega
    simp only [hi8, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow2 : 2 ^ (i + 1) ∣ 256 := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl]
      exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hpow2
    have h256 : 256 = (2 * q) * 2 ^ i := by
      rw [hq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ i) (2 * q)]
    have hrewrite : n * 256 + b.toNat = n * (2 * q) * 2 ^ i + b.toNat := by
      rw [h256]; simp only [Nat.mul_assoc]
    rw [hrewrite, Nat.mul_comm (n * (2 * q)) (2 ^ i),
      Nat.mul_add_div (Nat.pow_pos (by decide)),
      Nat.add_comm (n * (2 * q)),
      Nat.mul_left_comm n 2 q, Nat.add_mul_mod_self_left]
  · have hge : 8 ≤ i := by omega
    have hlt : i - 8 < w := by omega
    have hb0 : b.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) hge))
    simp only [hi8, decide_false, Bool.not_false, Bool.true_and, hlt,
      decide_true, hb0, Bool.false_or]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' hge]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm (n * 256) b.toNat,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt b.toNat_lt, Nat.zero_add]

private theorem bv_ofInt_ofBytes_cons {w : Nat} (b : UInt8) (bs : List UInt8) :
    BitVec.ofInt w (Int.ofBytes (b :: bs)) =
      BitVec.ofNat w b.toNat ||| (BitVec.ofInt w (Int.ofBytes bs) <<< 8) := by
  have hge : 0 ≤ Int.ofBytes bs := Int.ofBytes_ge_zero bs
  have hge' : 0 ≤ Int.ofBytes (b :: bs) := Int.ofBytes_ge_zero (b :: bs)
  have hb1 : BitVec.ofInt w (Int.ofBytes bs) = BitVec.ofNat w (Int.ofBytes bs).toNat := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg hge]
  have hb2 : BitVec.ofInt w (Int.ofBytes (b :: bs)) =
      BitVec.ofNat w (Int.ofBytes (b :: bs)).toNat := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg hge']
  rw [hb1, hb2, Int.ofBytes_cons,
    show (Int.ofBytes bs * 256 + (b.toNat : Int)).toNat = (Int.ofBytes bs).toNat * 256 + b.toNat by
      omega]
  exact bv_ofNat_cons_shl8 (Int.ofBytes bs).toNat b

private theorem getLsbD_ofBytes :
    ∀ (bs : List UInt8) (w i : Nat),
      i < w → i < 8 * bs.length →
      (BitVec.ofInt w (Int.ofBytes bs)).getLsbD i =
        match bs[i / 8]? with
        | some b => b.toBitVec.getLsbD (i % 8)
        | none => false
  | [], _, i, _, hlt => by simp at hlt
  | b :: bs, w, i, hiw, hlt => by
    rw [bv_ofInt_ofBytes_cons]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hiw,
      decide_true, Bool.true_and]
    by_cases hi8 : i < 8
    · have hdiv : i / 8 = 0 := Nat.div_eq_of_lt hi8
      have hmod : i % 8 = i := Nat.mod_eq_of_lt hi8
      simp only [hi8, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, hdiv, hmod,
        List.getElem?_cons_zero]
      rfl
    · have hge : 8 ≤ i := by omega
      have hb0 : b.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) hge))
      have hdiv : i / 8 = (i - 8) / 8 + 1 := by omega
      have hmod : i % 8 = (i - 8) % 8 := by omega
      have hiw' : i - 8 < w := by omega
      have hlt' : i - 8 < 8 * bs.length := by simp only [List.length_cons] at hlt; omega
      simp only [hi8, decide_false, Bool.not_false, Bool.true_and, hb0, Bool.false_or, hdiv,
        hmod, List.getElem?_cons_succ]
      exact getLsbD_ofBytes bs w (i - 8) hiw' hlt'

private theorem loadVal_bits8_iff {m : Mem 64} {a : BitVec 64} {b : BitVec 8} :
    loadVal m (.bits 8) a = some b ↔ ∃ u : UInt8, m.get? a = some u ∧ u.toBitVec = b := by
  dsimp only [loadVal]
  rw [show (Ty.bits 8).bytes = 1 from rfl, mem_loadInt_def, mem_loadBytes_def]
  have hrange : ((List.range 1).map (fun i => m.get? (a + BitVec.ofNat 64 i))).mapM id =
      (m.get? a).map (fun u => [u]) := by
    rw [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    cases m.get? a <;> simp [List.mapM, List.mapM.loop]
  rw [hrange]
  cases hm : m.get? a with
  | none => simp
  | some u =>
    simp only [Option.map_some, Option.bind_some, ofBits, Int.ofBytes, List.foldr_cons,
      List.foldr_nil, Int.zero_mul, Int.zero_add, Option.some.injEq]
    have hu : BitVec.ofInt 8 (u.toNat : Int) = u.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp
    rw [hu]
    constructor
    · intro h; exact ⟨u, rfl, h⟩
    · rintro ⟨u', hu', hbv⟩; cases hu'; exact hbv

private theorem mapM_id_eq_some_of_forall {α : Type} :
    ∀ (l : List (Option α)), (∀ x ∈ l, x.isSome) →
      ∃ vs : List α, l.mapM id = some vs ∧ vs.length = l.length ∧
        ∀ i, i < l.length → l[i]? = vs[i]?.map some
  | [], _ => ⟨[], rfl, rfl, fun _ hi => nomatch hi⟩
  | x :: xs, h => by
    have hx : x.isSome := h x List.mem_cons_self
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨vs, hvs, hlen, hget⟩ :=
      mapM_id_eq_some_of_forall xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨v :: vs, ?_, by simp [hlen], ?_⟩
    · simp only [List.mapM_cons, id_eq, hv, hvs, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some]
    · intro i hi
      cases i with
      | zero => simp [hv]
      | succ i' =>
        simp only [List.length_cons] at hi
        simpa using hget i' (by omega)

private theorem loadVal_gather_bits {m : Mem 64} {k : Nat} {a : BitVec 64}
    (hbytes : ∀ j, j < k → ∃ b : BitVec 8, loadVal m (.bits 8) (a + BitVec.ofNat 64 j) = some b) :
    ∃ w : BitVec (8 * k),
      loadVal m (.bits (8 * k)) a = some w ∧
      ∀ i, i < 8 * k → ∀ b : BitVec 8,
        loadVal m (.bits 8) (a + BitVec.ofNat 64 (i / 8)) = some b →
        w.getLsbD i = b.getLsbD (i % 8) := by
  let optList := (List.range k).map (fun j => m.get? (a + BitVec.ofNat 64 j))
  have hall : ∀ x ∈ optList, x.isSome := by
    intro x hx
    simp only [optList, List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hbytes j hj
    obtain ⟨u, hu, _⟩ := loadVal_bits8_iff.1 hb
    exact Option.isSome_iff_exists.2 ⟨u, hu⟩
  obtain ⟨bs, hbs, hlen, hget⟩ := mapM_id_eq_some_of_forall optList hall
  have hlenk : bs.length = k := by simpa [optList] using hlen
  have hloadBytes : m.loadBytes a k = some bs := by
    rw [mem_loadBytes_def]; exact hbs
  have hbytesTy : (Ty.bits (8 * k)).bytes = k := by
    simp only [Ty.bytes, Ty.size]; omega
  refine ⟨BitVec.ofInt (8 * k) (Int.ofBytes bs), ?_, ?_⟩
  · dsimp only [loadVal]
    rw [hbytesTy, mem_loadInt_def, hloadBytes]
    rfl
  · intro i hi b hlb
    have hiw : i < 8 * k := hi
    have hibs : i < 8 * bs.length := by rw [hlenk]; exact hi
    rw [getLsbD_ofBytes bs (8 * k) i hiw hibs]
    have hdiv : i / 8 < k := by omega
    have hoptLen : i / 8 < optList.length := by simp [optList, hdiv]
    have hopt : optList[i / 8]? = some (m.get? (a + BitVec.ofNat 64 (i / 8))) := by
      simp [optList, hdiv]
    have hget' := hget (i / 8) hoptLen
    rw [hopt] at hget'
    have hidx : bs[i / 8]? = some (bs[i / 8]'(by rw [hlenk]; exact hdiv)) :=
      List.getElem?_eq_getElem (by rw [hlenk]; exact hdiv)
    rw [hidx] at hget' ⊢
    simp only [Option.map_some, Option.some.injEq] at hget'
    obtain ⟨u, hu, hub⟩ := loadVal_bits8_iff.1 hlb
    rw [hget'] at hu
    cases hu
    dsimp only
    rw [hub]

/-! ## 2. Context, `FKeyTy`, `EnvWf`, `EnvVal`, `EnvFEnv`, and `GatherMapOk` -/

private theorem listGet?_lt {α : Type} :
    {l : List α} → {i : Nat} → {x : α} → listGet? l i = some x → i < l.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: tl, i + 1, _, h => Nat.succ_lt_succ (listGet?_lt (l := tl) h)

private theorem listGet?_pushTypes_right {α : Type} :
    ∀ (ts Γ : List α) (idx : Nat),
      listGet? (pushTypes ts Γ) (idx + ts.length) = listGet? Γ idx
  | [], _, _ => rfl
  | t :: ts, Γ, idx => by
    simp only [pushTypes, List.length_cons]
    rw [show idx + (ts.length + 1) = (idx + 1) + ts.length by omega]
    exact listGet?_pushTypes_right ts (t :: Γ) (idx + 1)

private theorem ctxTypes_length {α : Type} {f : α → Type} :
    {Γ : List α} → {vs : List ((a : α) × f a)} → CtxTypes Γ vs → Γ.length = vs.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h => congrArg Nat.succ (ctxTypes_length h)

private theorem castTy_eq_ty {f : Ty → Type} {t' t : Ty} {v' : f t'} {v : f t}
    (h : castTy t' t v' = some v) : ∃ eq : t' = t, eq ▸ v' = v := by
  cases t' <;> cases t <;> dsimp only [castTy] at h <;> try contradiction
  · cases h; exact ⟨rfl, rfl⟩
  · split at h <;> try contradiction
    next heq => subst heq; cases h; exact ⟨rfl, rfl⟩
  · split at h <;> try contradiction
    next heq => subst heq; cases h; exact ⟨rfl, rfl⟩
  · rename_i a1 b1 a2 b2
    cases h1 : tyDecEq a1 a2 <;> simp only [h1] at h
    · cases h
    · cases h2 : tyDecEq b1 b2 <;> simp only [h2] at h
      · cases h
      · next heq1 heq2 =>
        subst heq1; subst heq2; cases h; exact ⟨rfl, rfl⟩

private theorem ctxTypes_listGet?_rev {α : Type} {f : α → Type} :
    {Γ : List α} → {vs : List ((a : α) × f a)} → CtxTypes Γ vs →
    ∀ {i : Nat} {a : α} {v : f a}, listGet? vs i = some ⟨a, v⟩ → listGet? Γ i = some a
  | [], [], .nil, _, _, _, h => by cases h
  | a :: _, ⟨_, _⟩ :: _, .cons _, 0, _, _, h => by
    dsimp only [listGet?] at h
    cases h
    rfl
  | _ :: _, _ :: _, .cons hrest, i + 1, _, _, h => ctxTypes_listGet?_rev hrest h

private theorem lookupV_lt {V : Ty → Type} {vs : List ((t : Ty) × V t)} {t : Ty} {idx : Nat}
    {v : V t} (h : lookupV vs t idx = some v) : idx < vs.length := by
  dsimp only [lookupV] at h
  cases hg : listGet? vs idx with
  | none => rw [hg] at h; cases h
  | some p => exact listGet?_lt hg

@[expose, reducible] public def FKeyTy (Γ : List Ty) (inD : Nat) : FKey i64 → Prop
  | .imm _ => True
  | .var lvl => (lvl : Nat) < inD ∧ listGet? Γ (inD - 1 - (lvl : Nat)) = some i64

public theorem FKeyTy.pushTypes {Γ : List Ty} {inD : Nat} (ts : List Ty) {k : FKey i64}
    (hk : FKeyTy Γ inD k) : FKeyTy (LeanQbe.T.pushTypes ts Γ) (inD + ts.length) k := by
  cases k with
  | imm _ => trivial
  | var lvl =>
    dsimp only [FKeyTy] at hk ⊢
    let lvlN : Nat := lvl
    change lvlN < inD ∧ listGet? Γ (inD - 1 - lvlN) = some i64 at hk
    change lvlN < inD + ts.length ∧
      listGet? (LeanQbe.T.pushTypes ts Γ) (inD + ts.length - 1 - lvlN) = some i64
    obtain ⟨hlt, hget⟩ := hk
    refine ⟨by omega, ?_⟩
    rw [show inD + ts.length - 1 - lvlN = (inD - 1 - lvlN) + ts.length by omega,
      listGet?_pushTypes_right]
    exact hget

public theorem fKeyTy_levelArg_len {Γ : List Ty} {inD : Nat} (hlen : Γ.length = inD)
    {a : Arg K i64} (hc : checkArg Γ i64 a = true) :
    FKeyTy Γ inD (levelArg inD a) := by
  cases a with
  | imm _ => trivial
  | var idx =>
    dsimp only [levelArg, FKeyTy]
    let idxN : Nat := idx
    have hg : listGet? Γ idxN = some i64 := checkArg_eq_true_iff.mp hc
    have hlt : idxN < inD := hlen ▸ listGet?_lt hg
    change inD - 1 - idxN < inD ∧ listGet? Γ (inD - 1 - (inD - 1 - idxN)) = some i64
    refine ⟨by omega, ?_⟩
    rw [show inD - 1 - (inD - 1 - idxN) = idxN by omega]
    exact hg

private theorem checkArg_idxArg {Γ' : List Ty} {outD outLvl : Nat} {t : Ty}
    (hlt : outLvl < outD) (hg : listGet? Γ' (outD - 1 - outLvl) = some t) :
    checkArg Γ' t (idxArg outD (.var outLvl)) = true := by
  dsimp only [idxArg]
  simp [hlt]
  exact checkArg_eq_true_iff.mpr hg

@[expose] public def EnvWf (Γ Γ' : List Ty) (inD outD : Nat)
    (inEnv : Trie ((t : Ty) × K t)) : Prop :=
  Γ.length = inD ∧ Γ'.length = outD ∧
  ∀ (t : Ty) (idx : Nat), listGet? Γ idx = some t →
    ∃ outLvl : Nat, lookupEnv inD inEnv t idx = some outLvl ∧
      outLvl < outD ∧ listGet? Γ' (outD - 1 - outLvl) = some t

public theorem EnvWf.cons_fresh {Γ Γ' : List Ty} {inD outD : Nat} {inEnv : Trie ((t : Ty) × K t)}
    (he : EnvWf Γ Γ' inD outD inEnv) (t : Ty) :
    EnvWf (t :: Γ) (t :: Γ') (inD + 1) (outD + 1) (inEnv.insert inD ⟨t, outD⟩) := by
  obtain ⟨hl1, hl2, h⟩ := he
  refine ⟨by simp [hl1], by simp [hl2], ?_⟩
  intro u idx hg
  cases idx with
  | zero =>
    simp only [listGet?, Option.some.injEq] at hg; subst hg
    refine ⟨outD, ?_, Nat.lt_succ_self _, ?_⟩
    · simp [lookupEnv, Trie.find?_insert_self, PassFlatKit.castTy_self]
    · simp [listGet?]
  | succ idx' =>
    simp only [listGet?] at hg
    obtain ⟨outLvl, hlk, hlt, hg'⟩ := h u idx' hg
    have hltIdx : idx' < inD := hl1 ▸ listGet?_lt hg
    have hne : inD - 1 - idx' ≠ inD := by omega
    refine ⟨outLvl, ?_, Nat.lt_succ_of_lt hlt, ?_⟩
    · simp only [lookupEnv, show inD + 1 - 1 - (idx' + 1) = inD - 1 - idx' by omega,
        Trie.find?_insert_ne _ _ hne]
      exact hlk
    · rw [show outD + 1 - 1 - outLvl = (outD - 1 - outLvl) + 1 by omega]
      exact hg'

public theorem EnvWf.pushTypes {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} (he : EnvWf Γ Γ' inD outD inEnv) (ts : List Ty) :
    EnvWf (LeanQbe.T.pushTypes ts Γ) (LeanQbe.T.pushTypes ts Γ')
      (inD + ts.length) (outD + ts.length)
      (insertFreshWith (fun _ _ o => o) inD outD ts inEnv) := by
  induction ts generalizing Γ Γ' inD outD inEnv with
  | nil => exact he
  | cons t ts ih =>
    simp only [LeanQbe.T.pushTypes, insertFreshWith, List.length_cons]
    have h1 := ih (he.cons_fresh t)
    rwa [Nat.add_assoc inD 1 ts.length, Nat.add_comm 1 ts.length,
      Nat.add_assoc outD 1 ts.length, Nat.add_comm 1 ts.length] at h1

public theorem EnvWf.init (as : List Ty) :
    EnvWf (LeanQbe.T.pushTypes as []) (LeanQbe.T.pushTypes as []) as.length as.length
      (insertFreshWith (fun _ _ o => o) 0 0 as .empty) := by
  have he0 : EnvWf [] [] 0 0 .empty :=
    ⟨rfl, rfl, fun _ idx h => by cases idx <;> simp [listGet?] at h⟩
  simpa using he0.pushTypes as

public theorem EnvWf.cons_load_zext {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} (he : EnvWf Γ Γ' inD outD inEnv) (w n : Nat) :
    EnvWf (.bits n :: Γ) (.bits n :: .bits w :: Γ') (inD + 1) (outD + 2)
      (inEnv.insert inD ⟨.bits n, outD + 1⟩) := by
  obtain ⟨hl1, hl2, h⟩ := he
  refine ⟨by simp [hl1], by simp [hl2], ?_⟩
  intro u idx hg
  cases idx with
  | zero =>
    simp only [listGet?, Option.some.injEq] at hg; subst hg
    refine ⟨outD + 1, ?_, by omega, ?_⟩
    · simp [lookupEnv, Trie.find?_insert_self, PassFlatKit.castTy_self]
    · simp [listGet?]
  | succ idx' =>
    simp only [listGet?] at hg
    obtain ⟨outLvl, hlk, hlt, hg'⟩ := h u idx' hg
    have hltIdx : idx' < inD := hl1 ▸ listGet?_lt hg
    have hne : inD - 1 - idx' ≠ inD := by omega
    refine ⟨outLvl, ?_, by omega, ?_⟩
    · simp only [lookupEnv, show inD + 1 - 1 - (idx' + 1) = inD - 1 - idx' by omega,
        Trie.find?_insert_ne _ _ hne]
      exact hlk
    · rw [show outD + 2 - 1 - outLvl = (outD - 1 - outLvl) + 2 by omega]
      exact hg'

public theorem checkArg_remapArg {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} (he : EnvWf Γ Γ' inD outD inEnv)
    {t : Ty} (a : Arg K t) (hc : checkArg Γ t a = true) :
    checkArg Γ' t (remapArg inD outD inEnv a) = true := by
  cases a with
  | imm _ => rfl
  | var idx =>
    have hg := checkArg_eq_true_iff.mp hc
    obtain ⟨outLvl, hlk, hlt, hg'⟩ := he.2.2 t idx hg
    dsimp only [remapArg]
    rw [hlk]
    exact checkArg_idxArg hlt hg'

public theorem checkArgs_remapArgs {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} (he : EnvWf Γ Γ' inD outD inEnv) :
    {ts : List Ty} → (as : Tup (Arg K) ts) → checkArgs Γ as = true →
    checkArgs Γ' (remapArgs inD outD inEnv as) = true
  | [], (), _ => rfl
  | _ :: _, (a, as), hc => by
    simp only [checkArgs, Bool.and_eq_true] at hc ⊢
    exact ⟨checkArg_remapArg he a hc.1, checkArgs_remapArgs he as hc.2⟩

public theorem checkArg_remapFKey {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} (he : EnvWf Γ Γ' inD outD inEnv)
    {k : FKey i64} (hk : FKeyTy Γ inD k) :
    checkArg Γ' i64 (remapFKey outD inEnv k) = true := by
  cases k with
  | imm _ => rfl
  | var lvl =>
    dsimp only [FKeyTy] at hk
    let lvlN : Nat := lvl
    change lvlN < inD ∧ listGet? Γ (inD - 1 - lvlN) = some i64 at hk
    obtain ⟨hlt, hg⟩ := hk
    have hidx : inD - 1 - (inD - 1 - lvlN) = lvlN := by omega
    obtain ⟨outLvl, hlk, hltOut, hg'⟩ := he.2.2 i64 (inD - 1 - lvlN) hg
    dsimp only [lookupEnv] at hlk
    rw [hidx] at hlk
    cases hf : inEnv.find? lvlN with
    | none => rw [hf] at hlk; cases hlk
    | some p =>
      rcases p with ⟨t', v'⟩
      rw [hf] at hlk; dsimp only at hlk
      obtain ⟨heq, rfl⟩ := castTy_eq_ty hlk
      subst heq
      dsimp only [remapFKey]
      rw [hf]
      exact checkArg_idxArg hltOut hg'

@[expose] public def GatherMapWf (Γ : List Ty) (inD : Nat) (gm : Trie GatherEntry) : Prop :=
  ∀ lvl ge, gm.find? lvl = some ge →
    lvl < inD ∧ listGet? Γ (inD - 1 - lvl) = some (.bits ge.bits) ∧
    ∀ t ∈ ge.terms, 8 * (t.pos + 1) ≤ ge.bits ∧ FKeyTy Γ inD t.ptrArg

public theorem GatherMapWf.empty (Γ : List Ty) (inD : Nat) :
    GatherMapWf Γ inD .empty :=
  fun _ _ h => by simp [Trie.find?] at h

public theorem GatherMapWf.pushTypes {Γ : List Ty} {inD : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapWf Γ inD gm) (ts : List Ty) :
    GatherMapWf (LeanQbe.T.pushTypes ts Γ) (inD + ts.length) gm := by
  intro lvl ge hfind
  obtain ⟨hlt, hget, hts⟩ := hgm lvl ge hfind
  refine ⟨by omega, ?_, fun t ht => ⟨(hts t ht).1, (hts t ht).2.pushTypes ts⟩⟩
  rw [show inD + ts.length - 1 - lvl = (inD - 1 - lvl) + ts.length by omega,
    listGet?_pushTypes_right]
  exact hget

private theorem resolveGatherArg_wf {Γ : List Ty} {inD n : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapWf Γ inD gm) {a : Arg K (.bits n)} {ts : List ByteTerm}
    (hr : resolveGatherArg gm inD n a = some ts) :
    ∀ t ∈ ts, 8 * (t.pos + 1) ≤ n ∧ FKeyTy Γ inD t.ptrArg := by
  cases a with
  | imm c =>
    dsimp only [resolveGatherArg] at hr
    split at hr
    · simp only [Option.some.injEq] at hr; subst hr; intro _ h; cases h
    · cases hr
  | var idx =>
    dsimp only [resolveGatherArg] at hr
    cases hf : gm.find? (inD - 1 - idx) with
    | none => rw [hf] at hr; cases hr
    | some ge =>
      rw [hf] at hr
      dsimp only at hr
      split at hr
      · next hbits =>
        simp only [beq_iff_eq] at hbits
        simp only [Option.some.injEq] at hr
        subst hr; subst hbits
        exact (hgm _ _ hf).2.2
      · cases hr

public theorem computeLetGather_wf {Γ : List Ty} {inD : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapWf Γ inD gm) {as ts : List Ty} (code : OpCode as ts) (args : Tup (Arg K) as)
    {ge : GatherEntry} (hc : computeLetGather gm inD code args = some ge) :
    ts = [.bits ge.bits] ∧ ∀ t ∈ ge.terms, 8 * (t.pos + 1) ≤ ge.bits ∧ FKeyTy Γ inD t.ptrArg := by
  cases code with
  | copy t =>
    cases t <;> dsimp only [computeLetGather] at hc <;> try contradiction
    rcases args with ⟨a, ⟨⟩⟩
    cases hr : resolveGatherArg gm inD _ a with
    | none => rw [hr] at hc; cases hc
    | some _ => rw [hr] at hc; cases hc; exact ⟨rfl, resolveGatherArg_wf hgm hr⟩
  | add t | or t =>
    cases t <;> dsimp only [computeLetGather] at hc <;> try contradiction
    rcases args with ⟨a, b, ⟨⟩⟩
    cases hra : resolveGatherArg gm inD _ a <;> cases hrb : resolveGatherArg gm inD _ b <;>
      rw [hra, hrb] at hc <;> dsimp only at hc <;> try contradiction
    split at hc <;> cases hc
    refine ⟨rfl, fun t ht => ?_⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact resolveGatherArg_wf hgm hra t ht
    · exact resolveGatherArg_wf hgm hrb t ht
  | and t =>
    cases t with
    | bool | float _ | pair _ _ => cases hc
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only [computeLetGather] at hc
      cases b with
      | imm c =>
        dsimp only at hc
        cases hr : resolveGatherArg gm inD n a with
        | none => rw [hr] at hc; cases hc
        | some _ =>
          rw [hr] at hc; dsimp only at hc; split at hc <;> cases hc
          exact ⟨rfl, resolveGatherArg_wf hgm hr⟩
      | var idx =>
        cases a with
        | imm c =>
          dsimp only at hc
          cases hr : resolveGatherArg gm inD n (.var idx) with
          | none => rw [hr] at hc; cases hc
          | some _ =>
            rw [hr] at hc; dsimp only at hc; split at hc <;> cases hc
            exact ⟨rfl, resolveGatherArg_wf hgm hr⟩
        | var _ => cases hc
  | shl t =>
    cases t with
    | bool | float _ | pair _ _ => cases hc
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      cases b with
      | var _ => cases hc
      | imm c =>
        dsimp only [computeLetGather] at hc
        split at hc <;> try contradiction
        split at hc <;> try contradiction
        cases hr : resolveGatherArg gm inD n a with
        | none => rw [hr] at hc; cases hc
        | some _ =>
          rw [hr] at hc; dsimp only at hc
          split at hc
          · next hall =>
            cases hc
            refine ⟨rfl, fun t ht => ?_⟩
            simp only [List.mem_map] at ht
            obtain ⟨t', ht', rfl⟩ := ht
            have h1 := (List.all_eq_true.1 hall) t' ht'
            exact ⟨of_decide_eq_true h1, (resolveGatherArg_wf hgm hr t' ht').2⟩
          · cases hc
  | zext m n =>
    dsimp only [computeLetGather] at hc
    rcases args with ⟨a, ⟨⟩⟩
    split at hc <;> try contradiction
    cases hr : resolveGatherArg gm inD m a with
    | none => rw [hr] at hc; cases hc
    | some _ =>
      rw [hr] at hc; cases hc
      refine ⟨rfl, fun t ht => ?_⟩
      have h1 := resolveGatherArg_wf hgm hr t ht
      dsimp only
      exact ⟨by omega, h1.2⟩
  | trunc m n =>
    dsimp only [computeLetGather] at hc
    rcases args with ⟨a, ⟨⟩⟩
    split at hc <;> try contradiction
    cases hr : resolveGatherArg gm inD m a with
    | none => rw [hr] at hc; cases hc
    | some _ =>
      rw [hr] at hc; dsimp only at hc
      split at hc <;> try contradiction
      cases hc
      refine ⟨rfl, fun t ht => ?_⟩
      simp only [List.mem_filter] at ht
      exact ⟨of_decide_eq_true ht.2, (resolveGatherArg_wf hgm hr t ht.1).2⟩
  | _ => cases hc

public theorem matchGather_wf {Γ : List Ty} {inD : Nat} {ge : GatherEntry}
    (hge : ∀ t ∈ ge.terms, 8 * (t.pos + 1) ≤ ge.bits ∧ FKeyTy Γ inD t.ptrArg)
    {kBytes : Nat} {ptrKey : FKey i64} (hm : matchGather? ge = some (kBytes, ptrKey)) :
    8 * kBytes ≤ ge.bits ∧ FKeyTy Γ inD ptrKey := by
  dsimp only [matchGather?] at hm
  split at hm <;> try contradiction
  next hcond =>
  simp only [Bool.and_eq_true] at hcond
  cases hf : ge.terms.find? (fun t => t.pos == 0) with
  | none => rw [hf] at hm; cases hm
  | some t0 =>
    rw [hf] at hm; dsimp only at hm
    split at hm <;> try contradiction
    cases hm
    exact ⟨of_decide_eq_true hcond.1.2, (hge t0 (List.mem_of_find?_eq_some hf)).2⟩

@[expose] public def EnvVal (Γ Γ' : List Ty) (inD outD : Nat) (inEnv : Trie ((t : Ty) × K t))
    (inVs outVs : List ((t : Ty) × Val t)) : Prop :=
  CtxTypes Γ inVs ∧ CtxTypes Γ' outVs ∧
  inVs.length = inD ∧ outVs.length = outD ∧
  ∀ (t : Ty) (idx : Nat) (v : Val t), lookupV inVs t idx = some v →
    ∃ outLvl : Nat, lookupEnv inD inEnv t idx = some outLvl ∧
      outLvl < outD ∧ lookupV outVs t (outD - 1 - outLvl) = some v

public theorem EnvVal.toEnvWf {Γ Γ' : List Ty} {inD outD : Nat} {inEnv : Trie ((t : Ty) × K t)}
    {inVs outVs : List ((t : Ty) × Val t)} (h : EnvVal Γ Γ' inD outD inEnv inVs outVs) :
    EnvWf Γ Γ' inD outD inEnv := by
  obtain ⟨hΓ, hΓ', h1, h2, hv⟩ := h
  refine ⟨by rw [← h1]; exact ctxTypes_length hΓ,
    by rw [← h2]; exact ctxTypes_length hΓ', ?_⟩
  intro t idx hg
  obtain ⟨v, hget, _⟩ := ctxTypes_listGet? hΓ hg
  have hlk : lookupV inVs t idx = some v := by
    simp [lookupV, hget, PassFlatKit.castTy_self]
  obtain ⟨outLvl, hle, hlt, hlk'⟩ := hv t idx v hlk
  refine ⟨outLvl, hle, hlt, ?_⟩
  simp only [lookupV] at hlk'
  cases hg' : listGet? outVs (outD - 1 - outLvl) with
  | none => rw [hg'] at hlk'; cases hlk'
  | some p =>
    rcases p with ⟨t', v'⟩
    rw [hg'] at hlk'
    obtain ⟨ht', _⟩ := castTy_eq_ty hlk'
    subst ht'
    exact ctxTypes_listGet?_rev hΓ' hg'

public theorem EnvVal.cons_fresh {Γ Γ' : List Ty} {inD outD : Nat} {inEnv : Trie ((t : Ty) × K t)}
    {inVs outVs : List ((t : Ty) × Val t)} (he : EnvVal Γ Γ' inD outD inEnv inVs outVs)
    (t : Ty) (v : Val t) :
    EnvVal (t :: Γ) (t :: Γ') (inD + 1) (outD + 1) (inEnv.insert inD ⟨t, outD⟩)
      (⟨t, v⟩ :: inVs) (⟨t, v⟩ :: outVs) := by
  obtain ⟨hΓ, hΓ', h1, h2, hv⟩ := he
  refine ⟨.cons hΓ, .cons hΓ', by simp [h1], by simp [h2], ?_⟩
  intro u idx vu hlk
  cases idx with
  | zero =>
    simp only [lookupV, listGet?] at hlk
    obtain ⟨rfl, rfl⟩ := castTy_eq_ty hlk
    refine ⟨outD, ?_, Nat.lt_succ_self _, ?_⟩
    · simp [lookupEnv, Trie.find?_insert_self, PassFlatKit.castTy_self]
    · simp [lookupV, listGet?, PassFlatKit.castTy_self]
  | succ idx' =>
    have hlk' : lookupV inVs u idx' = some vu := hlk
    obtain ⟨outLvl, hle, hlt, hlkOut⟩ := hv u idx' vu hlk'
    have hltIdx : idx' < inD := h1 ▸ lookupV_lt hlk'
    have hne : inD - 1 - idx' ≠ inD := by omega
    refine ⟨outLvl, ?_, Nat.lt_succ_of_lt hlt, ?_⟩
    · simp only [lookupEnv, show inD + 1 - 1 - (idx' + 1) = inD - 1 - idx' by omega,
        Trie.find?_insert_ne _ _ hne]
      exact hle
    · rw [show outD + 1 - 1 - outLvl = (outD - 1 - outLvl) + 1 by omega]
      exact hlkOut

public theorem EnvVal.pushTup {Γ Γ' : List Ty} {inD outD : Nat} {inEnv : Trie ((t : Ty) × K t)}
    {inVs outVs : List ((t : Ty) × Val t)} (he : EnvVal Γ Γ' inD outD inEnv inVs outVs) :
    {ts : List Ty} → (xs : Tup Val ts) →
    EnvVal (LeanQbe.T.pushTypes ts Γ) (LeanQbe.T.pushTypes ts Γ')
      (inD + ts.length) (outD + ts.length)
      (insertFreshWith (fun _ _ o => o) inD outD ts inEnv)
      (LeanQbe.T.pushTup xs inVs) (LeanQbe.T.pushTup xs outVs)
  | [], () => he
  | t :: ts, (x, xs) => by
    simp only [LeanQbe.T.pushTypes, LeanQbe.T.pushTup, insertFreshWith, List.length_cons]
    have h1 := (he.cons_fresh t x).pushTup xs
    rwa [Nat.add_assoc inD 1 ts.length, Nat.add_comm 1 ts.length,
      Nat.add_assoc outD 1 ts.length, Nat.add_comm 1 ts.length] at h1

public theorem EnvVal.cons_load_zext {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} {inVs outVs : List ((t : Ty) × Val t)}
    (he : EnvVal Γ Γ' inD outD inEnv inVs outVs) (w n : Nat) (vw : BitVec w) (vn : BitVec n) :
    EnvVal (.bits n :: Γ) (.bits n :: .bits w :: Γ') (inD + 1) (outD + 2)
      (inEnv.insert inD ⟨.bits n, outD + 1⟩) (⟨.bits n, vn⟩ :: inVs)
      (⟨.bits n, vn⟩ :: ⟨.bits w, vw⟩ :: outVs) := by
  obtain ⟨hΓ, hΓ', h1, h2, hv⟩ := he
  refine ⟨.cons hΓ, .cons (.cons hΓ'), by simp [h1], by simp [h2], ?_⟩
  intro u idx vu hlk
  cases idx with
  | zero =>
    simp only [lookupV, listGet?] at hlk
    obtain ⟨rfl, rfl⟩ := castTy_eq_ty hlk
    refine ⟨outD + 1, ?_, by omega, ?_⟩
    · simp [lookupEnv, Trie.find?_insert_self, PassFlatKit.castTy_self]
    · simp [lookupV, listGet?, PassFlatKit.castTy_self]
  | succ idx' =>
    have hlk' : lookupV inVs u idx' = some vu := hlk
    obtain ⟨outLvl, hle, hlt, hlkOut⟩ := hv u idx' vu hlk'
    have hltIdx : idx' < inD := h1 ▸ lookupV_lt hlk'
    have hne : inD - 1 - idx' ≠ inD := by omega
    refine ⟨outLvl, ?_, by omega, ?_⟩
    · simp only [lookupEnv, show inD + 1 - 1 - (idx' + 1) = inD - 1 - idx' by omega,
        Trie.find?_insert_ne _ _ hne]
      exact hle
    · rw [show outD + 2 - 1 - outLvl = (outD - 1 - outLvl) + 2 by omega]
      exact hlkOut

private theorem denoteArg_idxArg {outVs : List ((t : Ty) × Val t)} {outD outLvl : Nat}
    {t : Ty} {v : Val t} (hlt : outLvl < outD)
    (hlk : lookupV outVs t (outD - 1 - outLvl) = some v) :
    denoteArg outVs (idxArg outD (.var outLvl)) = some (.var v) := by
  dsimp only [denoteArg, idxArg]
  simp [hlt, hlk]

public theorem denoteArg_remapArg {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} {inVs outVs : List ((t : Ty) × Val t)}
    (he : EnvVal Γ Γ' inD outD inEnv inVs outVs) {t : Ty} (a : Arg K t)
    (hc : checkArg Γ t a = true) :
    ∃ av, denoteArg inVs a = some av ∧ denoteArg outVs (remapArg inD outD inEnv a) = some av := by
  cases a with
  | imm c => exact ⟨.imm c, rfl, rfl⟩
  | var idx =>
    obtain ⟨v, hget, _⟩ := ctxTypes_listGet? he.1 (checkArg_eq_true_iff.mp hc)
    have hlk : lookupV inVs t idx = some v := by simp [lookupV, hget, PassFlatKit.castTy_self]
    obtain ⟨outLvl, hle, hlt, hlkOut⟩ := he.2.2.2.2 t idx v hlk
    refine ⟨.var v, by simp [denoteArg, hlk], ?_⟩
    dsimp only [remapArg]
    rw [hle]
    exact denoteArg_idxArg hlt hlkOut

public theorem denoteArgs_remapArgs {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} {inVs outVs : List ((t : Ty) × Val t)}
    (he : EnvVal Γ Γ' inD outD inEnv inVs outVs) :
    {ts : List Ty} → (as : Tup (Arg K) ts) → checkArgs Γ as = true →
    ∃ avs, denoteArgs inVs as = some avs ∧ denoteArgs outVs (remapArgs inD outD inEnv as) = some avs
  | [], (), _ => ⟨(), rfl, rfl⟩
  | _ :: _, (a, as), hc => by
    simp only [checkArgs, Bool.and_eq_true] at hc
    obtain ⟨av, ha1, ha2⟩ := denoteArg_remapArg he a hc.1
    obtain ⟨avs, has1, has2⟩ := denoteArgs_remapArgs he as hc.2
    exact ⟨(av, avs), by simp [denoteArgs, ha1, has1], by simp [remapArgs, denoteArgs, ha2, has2]⟩

@[expose] public def EnvFEnv (ρ : FEnv) (inD : Nat) (inVs : List ((t : Ty) × Val t)) : Prop :=
  inVs.length = inD ∧
  ∀ (t : Ty) (idx : Nat) (v : Val t), lookupV inVs t idx = some v →
    idx < inD ∧ ρ t (inD - 1 - idx) = v

public theorem EnvFEnv.cons {ρ : FEnv} {inD : Nat} {inVs : List ((t : Ty) × Val t)}
    (h : EnvFEnv ρ inD inVs) (t : Ty) (v : Val t) :
    EnvFEnv (fupd ρ inD v) (inD + 1) (⟨t, v⟩ :: inVs) := by
  obtain ⟨hlen, hv⟩ := h
  refine ⟨by simp [hlen], ?_⟩
  intro u idx vu hlk
  cases idx with
  | zero =>
    simp only [lookupV, listGet?] at hlk
    obtain ⟨rfl, rfl⟩ := castTy_eq_ty hlk
    refine ⟨by omega, ?_⟩
    rw [show inD + 1 - 1 - 0 = inD by omega, fupd_eq]
  | succ idx' =>
    obtain ⟨hlt, hρ⟩ := hv u idx' vu hlk
    refine ⟨by omega, ?_⟩
    rw [show inD + 1 - 1 - (idx' + 1) = inD - 1 - idx' by omega,
      fupd_ne ρ v (by omega)]
    exact hρ

public theorem EnvFEnv.pushTup {ρ : FEnv} {inD : Nat} {inVs : List ((t : Ty) × Val t)}
    (h : EnvFEnv ρ inD inVs) :
    {ts : List Ty} → (xs : Tup Val ts) →
    EnvFEnv (fupdTup ρ inD xs) (inD + ts.length) (LeanQbe.T.pushTup xs inVs)
  | [], () => h
  | t :: ts, (x, xs) => by
    simp only [fupdTup, LeanQbe.T.pushTup, List.length_cons]
    have h1 := (h.cons t x).pushTup xs
    rwa [Nat.add_assoc inD 1 ts.length, Nat.add_comm 1 ts.length] at h1

public theorem denoteArg_remapFKey {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} {inVs outVs : List ((t : Ty) × Val t)} {ρ : FEnv}
    (he : EnvVal Γ Γ' inD outD inEnv inVs outVs) (hρ : EnvFEnv ρ inD inVs)
    {k : FKey i64} (hk : FKeyTy Γ inD k) :
    ∃ av, denoteArg outVs (remapFKey outD inEnv k) = some av ∧ av.val = FKey.fev ρ k := by
  cases k with
  | imm c => exact ⟨.imm c, rfl, rfl⟩
  | var lvl =>
    dsimp only [FKeyTy] at hk
    let lvlN : Nat := lvl
    change lvlN < inD ∧ listGet? Γ (inD - 1 - lvlN) = some i64 at hk
    obtain ⟨hlt, hg⟩ := hk
    obtain ⟨v, hget, _⟩ := ctxTypes_listGet? he.1 hg
    have hlk : lookupV inVs i64 (inD - 1 - lvlN) = some v := by
      simp [lookupV, hget, PassFlatKit.castTy_self]
    have hρv : ρ i64 lvlN = v := by
      have h1 := (hρ.2 i64 (inD - 1 - lvlN) v hlk).2
      rwa [show inD - 1 - (inD - 1 - lvlN) = lvlN by omega] at h1
    obtain ⟨outLvl, hle, hltOut, hlkOut⟩ := he.2.2.2.2 i64 (inD - 1 - lvlN) v hlk
    dsimp only [lookupEnv] at hle
    rw [show inD - 1 - (inD - 1 - lvlN) = lvlN by omega] at hle
    cases hf : inEnv.find? lvlN with
    | none => rw [hf] at hle; cases hle
    | some p =>
      rcases p with ⟨t', v'⟩
      rw [hf] at hle; dsimp only at hle
      obtain ⟨rfl, rfl⟩ := castTy_eq_ty hle
      refine ⟨.var v, ?_, hρv.symm⟩
      dsimp only [remapFKey]
      rw [hf]
      exact denoteArg_idxArg hltOut hlkOut

@[expose] public def TupFLt (b : Nat) : {ts : List Ty} → Tup FKey ts → Prop
  | [], () => True
  | _ :: _, (k, ks) => FKey.FLt b k ∧ TupFLt b ks

@[expose] public def tupFev (ρ : FEnv) : {ts : List Ty} → Tup FKey ts → Tup Val ts
  | [], () => ()
  | _ :: _, (k, ks) => (FKey.fev ρ k, tupFev ρ ks)

public theorem levelArg_fev {Γ : List Ty} {inD : Nat} {inVs : List ((t : Ty) × Val t)}
    {ρ : FEnv} (hΓ : CtxTypes Γ inVs) (hρ : EnvFEnv ρ inD inVs)
    {t : Ty} {a : Arg K t} {av : Arg Val t}
    (hc : checkArg Γ t a = true) (hd : denoteArg inVs a = some av) :
    FKey.FLt inD (levelArg inD a) ∧ FKey.fev ρ (levelArg inD a) = av.val := by
  cases a with
  | imm c => simp [denoteArg] at hd; subst hd; exact ⟨trivial, rfl⟩
  | var idx =>
    obtain ⟨v, hget, _⟩ := ctxTypes_listGet? hΓ (checkArg_eq_true_iff.mp hc)
    have hlk : lookupV inVs t idx = some v := by simp [lookupV, hget, PassFlatKit.castTy_self]
    simp only [denoteArg, hlk, Option.some.injEq] at hd; subst hd
    obtain ⟨hlt, hρv⟩ := hρ.2 t idx v hlk
    dsimp only [levelArg, FKey.FLt, FKey.fev]
    change inD - 1 - (idx : Nat) < inD ∧ ρ t (inD - 1 - (idx : Nat)) = v
    exact ⟨by omega, hρv⟩

public theorem levelArgs_fev {Γ : List Ty} {inD : Nat} {inVs : List ((t : Ty) × Val t)}
    {ρ : FEnv} (hΓ : CtxTypes Γ inVs) (hρ : EnvFEnv ρ inD inVs) :
    {ts : List Ty} → {as : Tup (Arg K) ts} → {avs : Tup (Arg Val) ts} →
    checkArgs Γ as = true → denoteArgs inVs as = some avs →
    TupFLt inD (levelArgs inD as) ∧ tupFev ρ (levelArgs inD as) = vals avs
  | [], (), (), _, hd => by cases hd; exact ⟨trivial, rfl⟩
  | _ :: _, (a, as), avs, hc, hd => by
    simp only [checkArgs, Bool.and_eq_true] at hc
    dsimp only [denoteArgs] at hd
    cases hda : denoteArg inVs a <;> cases hdas : denoteArgs inVs as <;>
      rw [hda, hdas] at hd <;> dsimp only at hd <;> try contradiction
    cases hd
    obtain ⟨h1a, h2a⟩ := levelArg_fev hΓ hρ hc.1 hda
    obtain ⟨h1as, h2as⟩ := levelArgs_fev hΓ hρ hc.2 hdas
    exact ⟨⟨h1a, h1as⟩, Prod.ext h2a h2as⟩

/-! ## 2b. Symbolic Address Map (`BaseOffOk`, `stepBaseOff_good`) -/

private theorem fkey64Beq_iff_eq : {a b : FKey i64} → fkey64Beq a b = true ↔ a = b
  | a, b => by cases a <;> cases b <;> simp [fkey64Beq]

private theorem fkey32Beq_iff_eq : {a b : FKey (.bits 32)} → fkey32Beq a b = true ↔ a = b
  | a, b => by cases a <;> cases b <;> simp [fkey32Beq]

private theorem idxKeyBeq_iff_eq : {a b : IdxKey} → idxKeyBeq a b = true ↔ a = b
  | a, b => by cases a <;> cases b <;> simp [idxKeyBeq, fkey64Beq_iff_eq, fkey32Beq_iff_eq]

private theorem sameBase_iff {a b : MemAddrKey} :
    a.sameBase b = true ↔ a.base = b.base ∧ a.idx = b.idx ∧ a.scale = b.scale := by
  simp only [MemAddrKey.sameBase, Bool.and_eq_true, fkey64Beq_iff_eq, idxKeyBeq_iff_eq, beq_iff_eq,
    and_assoc]

@[expose] public def idxKeyEval (ρ : FEnv) : IdxKey → BitVec 64
  | .none => 0#64
  | .k64 k => FKey.fev ρ k
  | .zext32 k => (FKey.fev ρ k).setWidth 64
  | .sext32 k => (FKey.fev ρ k).signExtend 64

@[expose] public def idxKeyFLt (next : Nat) : IdxKey → Prop
  | .none => True
  | .k64 k => FKey.FLt next k
  | .zext32 k => FKey.FLt next k
  | .sext32 k => FKey.FLt next k

private theorem idxKeyFLt.le {b₁ b₂ : Nat} (h : b₁ ≤ b₂) :
    {ik : IdxKey} → idxKeyFLt b₁ ik → idxKeyFLt b₂ ik
  | .none, _ => trivial
  | .k64 _, hk => FKey.FLt.le h hk
  | .zext32 _, hk => FKey.FLt.le h hk
  | .sext32 _, hk => FKey.FLt.le h hk

private theorem idxKeyFLt.mono {b : Nat} {ik : IdxKey} (h : idxKeyFLt b ik) :
    idxKeyFLt (b + 1) ik :=
  idxKeyFLt.le (Nat.le_succ b) h

private theorem idxKeyEval_congr {ρ₁ ρ₂ : FEnv} {b : Nat}
    (h : ∀ {u} {k : FKey u}, FKey.FLt b k → FKey.fev ρ₁ k = FKey.fev ρ₂ k) :
    {ik : IdxKey} → idxKeyFLt b ik → idxKeyEval ρ₁ ik = idxKeyEval ρ₂ ik
  | .none, _ => rfl
  | .k64 _, hk => h hk
  | .zext32 _, hk => congrArg (BitVec.setWidth 64) (h hk)
  | .sext32 _, hk => congrArg (BitVec.signExtend 64) (h hk)

private theorem idxKeyEval_fupd {ρ : FEnv} {b : Nat} {u : Ty} (v : Val u) :
    {ik : IdxKey} → idxKeyFLt b ik → idxKeyEval (fupd ρ b v) ik = idxKeyEval ρ ik :=
  fun h => idxKeyEval_congr (fun hk => FKey.fev_fupd v hk) h

private theorem idxKeyEval_fupdTup {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts) :
    {ik : IdxKey} → idxKeyFLt b ik → idxKeyEval (fupdTup ρ b xs) ik = idxKeyEval ρ ik :=
  fun h => idxKeyEval_congr (fun hk => FKey.fev_fupdTup xs hk) h

@[expose] public def addrBaseEval (ρ : FEnv) (ak : MemAddrKey) : BitVec 64 :=
  FKey.fev ρ ak.base + idxKeyEval ρ ak.idx * ak.scale

@[expose] public def addrEval (ρ : FEnv) (ak : MemAddrKey) : BitVec 64 :=
  addrBaseEval ρ ak + ak.off

@[expose] public def addrFLt (next : Nat) (ak : MemAddrKey) : Prop :=
  FKey.FLt next ak.base ∧ idxKeyFLt next ak.idx

private theorem addrFLt.le {b₁ b₂ : Nat} (h : b₁ ≤ b₂) {ak : MemAddrKey} (hk : addrFLt b₁ ak) :
    addrFLt b₂ ak :=
  ⟨hk.1.le h, idxKeyFLt.le h hk.2⟩

public theorem addrFLt.mono {b : Nat} {ak : MemAddrKey} (h : addrFLt b ak) :
    addrFLt (b + 1) ak :=
  addrFLt.le (Nat.le_succ b) h

private theorem addrEval_fupd {ρ : FEnv} {b : Nat} {u : Ty} (v : Val u) {ak : MemAddrKey}
    (h : addrFLt b ak) : addrEval (fupd ρ b v) ak = addrEval ρ ak := by
  simp only [addrEval, addrBaseEval, FKey.fev_fupd v h.1, idxKeyEval_fupd v h.2]

private theorem addrEval_fupdTup {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts)
    {ak : MemAddrKey} (h : addrFLt b ak) : addrEval (fupdTup ρ b xs) ak = addrEval ρ ak := by
  simp only [addrEval, addrBaseEval, FKey.fev_fupdTup xs h.1, idxKeyEval_fupdTup xs h.2]

private theorem addrBaseEval_eq_of_sameBase (ρ : FEnv) {a b : MemAddrKey}
    (h : a.sameBase b = true) :
    addrBaseEval ρ a = addrBaseEval ρ b := by
  obtain ⟨h1, h2, h3⟩ := sameBase_iff.1 h
  simp only [addrBaseEval, h1, h2, h3]

@[expose] public def BaseOffOk (ρ : FEnv) (next : Nat) (m : BaseOffMap) : Prop :=
  (∀ i < next,
    let e := m.getD i ⟨.var i, .k64 (.var i)⟩
    addrFLt next e.ak ∧ addrEval ρ e.ak = ρ i64 i ∧
    idxKeyFLt next e.idxSelf ∧ idxKeyEval ρ e.idxSelf = ρ i64 i) ∧
  (∀ i ≥ next, m.find? i = none)

public theorem BaseOffOk.empty (ρ : FEnv) (next : Nat) :
    BaseOffOk ρ next .empty := by
  refine ⟨fun i hi => ?_, fun _ _ => rfl⟩
  simp only [Trie.getD_empty]
  exact ⟨⟨hi, trivial⟩, by simp [addrEval, addrBaseEval, MemAddrKey.var, idxKeyEval,
    FKey.fev], hi, rfl⟩

private theorem BaseOffOk.entry_fupd {ρ : FEnv} {next i : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) {u : Ty} (v : Val u) (hlt : i < next) :
    let e := m.getD i ⟨.var i, .k64 (.var i)⟩
    addrFLt (next + 1) e.ak ∧ addrEval (fupd ρ next v) e.ak = fupd ρ next v i64 i ∧
    idxKeyFLt (next + 1) e.idxSelf ∧
    idxKeyEval (fupd ρ next v) e.idxSelf = fupd ρ next v i64 i := by
  obtain ⟨hflt, hev, hiflt, hiev⟩ := hm.1 i hlt
  refine ⟨addrFLt.mono hflt, ?_, idxKeyFLt.mono hiflt, ?_⟩
  · rw [addrEval_fupd v hflt, fupd_ne ρ v (Nat.ne_of_lt hlt)]; exact hev
  · rw [idxKeyEval_fupd v hiflt, fupd_ne ρ v (Nat.ne_of_lt hlt)]; exact hiev

public theorem BaseOffOk.upd_fupd {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) {u : Ty} (v : Val u) :
    BaseOffOk (fupd ρ next v) (next + 1) m := by
  refine ⟨fun i hi => ?_, fun i hi => hm.2 i (by omega)⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hlt | rfl
  · exact hm.entry_fupd v hlt
  · have hnone := hm.2 i (Nat.le_refl i)
    simp only [Trie.getD, hnone, Option.getD_none]
    exact ⟨⟨hi, trivial⟩, by simp [addrEval, addrBaseEval, MemAddrKey.var,
      idxKeyEval, FKey.fev], hi, rfl⟩

public theorem BaseOffOk.upd_fupdTup {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) :
    {ts : List Ty} → (xs : Tup Val ts) → BaseOffOk (fupdTup ρ next xs) (next + ts.length) m
  | [], () => hm
  | _ :: ts, (x, xs) => by
    simp only [fupdTup, List.length_cons]
    have h1 := (hm.upd_fupd x).upd_fupdTup xs
    rwa [show next + 1 + ts.length = next + (ts.length + 1) by omega] at h1

private theorem BaseOffOk.insert_next {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) (v : Val i64) {e : BaseOffEntry}
    (hakFlt : addrFLt (next + 1) e.ak) (hakEv : addrEval (fupd ρ next v) e.ak = v)
    (hiFlt : idxKeyFLt (next + 1) e.idxSelf) (hiEv : idxKeyEval (fupd ρ next v) e.idxSelf = v) :
    BaseOffOk (fupd ρ next v) (next + 1) (m.insert next e) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hlt | rfl
    · rw [Trie.getD_insert_ne m e ⟨.var i, .k64 (.var i)⟩ (Nat.ne_of_lt hlt)]
      exact hm.entry_fupd v hlt
    · simp only [Trie.getD_insert_self]
      refine ⟨hakFlt, ?_, hiFlt, ?_⟩
      · rw [fupd_eq]; exact hakEv
      · rw [fupd_eq]; exact hiEv
  · rw [Trie.find?_insert_ne m e (by omega)]
    exact hm.2 i (by omega)

private theorem BaseOffOk.insert_old {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) (v : Val i64) {e : BaseOffEntry}
    (hakFlt : addrFLt next e.ak) (hakEv : addrEval ρ e.ak = v)
    (hiFlt : idxKeyFLt next e.idxSelf) (hiEv : idxKeyEval ρ e.idxSelf = v) :
    BaseOffOk (fupd ρ next v) (next + 1) (m.insert next e) :=
  hm.insert_next v (addrFLt.mono hakFlt) ((addrEval_fupd v hakFlt).trans hakEv)
    (idxKeyFLt.mono hiFlt) ((idxKeyEval_fupd v hiFlt).trans hiEv)

private theorem resolveEntry_good {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) {k : FKey i64} (hk : FKey.FLt next k) :
    addrFLt next (resolveEntry m k).ak ∧ addrEval ρ (resolveEntry m k).ak = FKey.fev ρ k ∧
    idxKeyFLt next (resolveEntry m k).idxSelf ∧
    idxKeyEval ρ (resolveEntry m k).idxSelf = FKey.fev ρ k := by
  cases k with
  | var i => exact hm.1 i hk
  | imm c =>
    dsimp only [resolveEntry]
    refine ⟨⟨trivial, trivial⟩, by simp [addrEval, addrBaseEval, MemAddrKey.const,
      idxKeyEval, FKey.fev], ?_, ?_⟩
    · split <;> trivial
    · split
      · next h => simp [idxKeyEval, beq_iff_eq.1 h, FKey.fev]
      · rfl

public theorem resolveKey_good {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) {k : FKey i64} (hk : FKey.FLt next k) :
    addrFLt next (resolveKey m k) ∧ addrEval ρ (resolveKey m k) = FKey.fev ρ k :=
  ⟨(resolveEntry_good hm hk).1, (resolveEntry_good hm hk).2.1⟩

private theorem resolveIdx_good {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) {k : FKey i64} (hk : FKey.FLt next k) :
    idxKeyFLt next (resolveIdx m k) ∧ idxKeyEval ρ (resolveIdx m k) = FKey.fev ρ k :=
  ⟨(resolveEntry_good hm hk).2.2.1, (resolveEntry_good hm hk).2.2.2⟩

private theorem bv_add4 (a b c d : BitVec 64) : (a + c) + (b + d) = (a + b) + (c + d) := by
  rw [BitVec.add_assoc a c, BitVec.add_comm c (b + d), BitVec.add_assoc b d c,
    ← BitVec.add_assoc a b (d + c), BitVec.add_comm d c]

private theorem addAddr_off_l {ρ : FEnv} {next : Nat} {ka kb : MemAddrKey} {vx vy : Val i64}
    (hkB : addrFLt next kb) (evA : addrEval ρ ka = vx) (evB : addrEval ρ kb = vy)
    (hc : (fkey64Beq ka.base (.imm 0#64) && ka.scale == 0#64) = true) :
    addrFLt next { kb with off := kb.off + ka.off } ∧
      addrEval ρ { kb with off := kb.off + ka.off } = vx + vy := by
  simp only [Bool.and_eq_true, fkey64Beq_iff_eq, beq_iff_eq] at hc
  have ha : ka.off = vx := by
    simpa [addrEval, addrBaseEval, hc.1, hc.2, FKey.fev] using evA
  refine ⟨hkB, ?_⟩
  simp only [addrEval, addrBaseEval] at evB ⊢
  rw [← BitVec.add_assoc, evB, ha, BitVec.add_comm]

private theorem addAddr_bs_l {ρ : FEnv} {next : Nat} {ka kb : MemAddrKey} {vx vy : Val i64}
    (hkA : addrFLt next ka) (hkB : addrFLt next kb)
    (evA : addrEval ρ ka = vx) (evB : addrEval ρ kb = vy)
    (hc : (ka.scale == 0#64 && fkey64Beq kb.base (.imm 0#64)) = true) :
    addrFLt next { base := ka.base, idx := kb.idx, scale := kb.scale, off := ka.off + kb.off } ∧
      addrEval ρ { base := ka.base, idx := kb.idx, scale := kb.scale, off := ka.off + kb.off } =
        vx + vy := by
  simp only [Bool.and_eq_true, fkey64Beq_iff_eq, beq_iff_eq] at hc
  have ha1 : FKey.fev ρ ka.base + ka.off = vx := by
    simpa [addrEval, addrBaseEval, hc.1] using evA
  have ha2 : idxKeyEval ρ kb.idx * kb.scale + kb.off = vy := by
    simpa [addrEval, addrBaseEval, hc.2, FKey.fev] using evB
  refine ⟨⟨hkA.1, hkB.2⟩, ?_⟩
  simp only [addrEval, addrBaseEval]; rw [bv_add4, ha1, ha2]

private theorem addAddr_var2 {ρ : FEnv} {next : Nat} {v₁ v₂ : Nat} {k₂ : IdxKey}
    {o₁ o₂ : BitVec 64} {x y : Val i64} (hv : FKey.FLt next (.var v₁ : FKey i64))
    (hkf : idxKeyFLt next k₂) (hke : idxKeyEval ρ k₂ = FKey.fev ρ (.var v₂ : FKey i64))
    (hx : FKey.fev ρ (.var v₁ : FKey i64) + o₁ = x)
    (hy : FKey.fev ρ (.var v₂ : FKey i64) + o₂ = y) :
    addrFLt next { base := .var v₁, idx := k₂, scale := 1#64, off := o₁ + o₂ } ∧
      addrEval ρ { base := .var v₁, idx := k₂, scale := 1#64, off := o₁ + o₂ } = x + y := by
  refine ⟨⟨hv, hkf⟩, ?_⟩
  simp only [addrEval, addrBaseEval, hke, BitVec.mul_one]
  rw [bv_add4, hx, hy]

private theorem addAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffOk ρ next m)
    {x y : FKey i64} (hx : FKey.FLt next x) (hy : FKey.FLt next y) {ak : MemAddrKey}
    (h : addAddr m x y = some ak) :
    addrFLt next ak ∧ addrEval ρ ak = FKey.fev ρ x + FKey.fev ρ y := by
  obtain ⟨h1Flt, h1Ev⟩ := resolveKey_good hm hx
  obtain ⟨h2Flt, h2Ev⟩ := resolveKey_good hm hy
  dsimp only [addAddr] at h
  by_cases c1 : (fkey64Beq (resolveKey m x).base (.imm 0#64) &&
      (resolveKey m x).scale == 0#64) = true
  · simp only [c1, ↓reduceIte, Option.some.injEq] at h; subst h
    exact addAddr_off_l h2Flt h1Ev h2Ev c1
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c2 : (fkey64Beq (resolveKey m y).base (.imm 0#64) &&
      (resolveKey m y).scale == 0#64) = true
  · simp only [c2, ↓reduceIte, Option.some.injEq] at h; subst h
    simpa [BitVec.add_comm] using addAddr_off_l h1Flt h2Ev h1Ev c2
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c3 : ((resolveKey m x).scale == 0#64 &&
      fkey64Beq (resolveKey m y).base (.imm 0#64)) = true
  · simp only [c3, ↓reduceIte, Option.some.injEq] at h; subst h
    exact addAddr_bs_l h1Flt h2Flt h1Ev h2Ev c3
  simp only [c3, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c4 : ((resolveKey m y).scale == 0#64 &&
      fkey64Beq (resolveKey m x).base (.imm 0#64)) = true
  · simp only [c4, ↓reduceIte, Option.some.injEq] at h; subst h
    have r := addAddr_bs_l h2Flt h1Flt h2Ev h1Ev c4
    refine ⟨r.1, by
      simpa [BitVec.add_comm (resolveKey m x).off, BitVec.add_comm (FKey.fev ρ y)] using r.2⟩
  simp only [c4, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c5 : ((resolveKey m x).scale == 0#64 && (resolveKey m y).scale == 0#64) = true
  · simp only [c5, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at c5
    have ha1 : FKey.fev ρ (resolveKey m x).base + (resolveKey m x).off = FKey.fev ρ x := by
      simpa [addrEval, addrBaseEval, c5.1] using h1Ev
    have ha2 : FKey.fev ρ (resolveKey m y).base + (resolveKey m y).off = FKey.fev ρ y := by
      simpa [addrEval, addrBaseEval, c5.2] using h2Ev
    cases hb1 : (resolveKey m x).base with
    | imm _ => rw [hb1] at h; cases h
    | var v₁ =>
      cases hb2 : (resolveKey m y).base with
      | imm _ => rw [hb1, hb2] at h; cases h
      | var v₂ =>
        rw [hb1, hb2] at h
        have hv1 : FKey.FLt next (.var v₁) := hb1 ▸ h1Flt.1
        have hv2 : FKey.FLt next (.var v₂) := hb2 ▸ h2Flt.1
        obtain ⟨hi1Flt, hi1Ev⟩ := resolveIdx_good hm hv1
        obtain ⟨hi2Flt, hi2Ev⟩ := resolveIdx_good hm hv2
        by_cases hlt1 : v₁ < v₂
        · simp only [hlt1, ↓reduceIte, Option.some.injEq] at h; subst h
          exact addAddr_var2 hv1 hi2Flt hi2Ev (hb1 ▸ ha1) (hb2 ▸ ha2)
        · simp only [hlt1, ↓reduceIte] at h
          by_cases hlt2 : v₂ < v₁
          · simp only [hlt2, ↓reduceIte, Option.some.injEq] at h; subst h
            have r := addAddr_var2 hv2 hi1Flt hi1Ev (hb2 ▸ ha2) (hb1 ▸ ha1)
            exact ⟨r.1, by rw [BitVec.add_comm (resolveKey m x).off, r.2, BitVec.add_comm]⟩
          · simp only [hlt2, ↓reduceIte, Option.some.injEq] at h; subst h
            have heqv : v₁ = v₂ := Nat.le_antisymm (Nat.le_of_not_lt hlt2) (Nat.le_of_not_lt hlt1)
            refine ⟨⟨trivial, hi1Flt⟩, ?_⟩
            simp only [addrEval, addrBaseEval, hi1Ev]
            rw [show FKey.fev ρ (Arg.imm 0#64 : FKey i64) = 0#64 from rfl, BitVec.zero_add,
              show (2#64 : BitVec 64) = 1#64 + 1#64 from rfl, BitVec.mul_add, BitVec.mul_one,
              bv_add4]
            have h1' : FKey.fev ρ (Arg.var v₁ : FKey i64) + (resolveKey m x).off = FKey.fev ρ x :=
              hb1 ▸ ha1
            have h2' : FKey.fev ρ (Arg.var v₁ : FKey i64) + (resolveKey m y).off =
                FKey.fev ρ y := by
              rw [heqv, ← hb2]; exact ha2
            rw [h1', h2']
  · simp only [c5, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem subAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffOk ρ next m)
    {x y : FKey i64} (hx : FKey.FLt next x) (hy : FKey.FLt next y) {ak : MemAddrKey}
    (h : subAddr m x y = some ak) :
    addrFLt next ak ∧ addrEval ρ ak = FKey.fev ρ x - FKey.fev ρ y := by
  obtain ⟨h1Flt, h1Ev⟩ := resolveKey_good hm hx
  obtain ⟨_, h2Ev⟩ := resolveKey_good hm hy
  dsimp only [subAddr] at h
  by_cases c : (fkey64Beq (resolveKey m y).base (.imm 0#64) &&
      (resolveKey m y).scale == 0#64) = true
  · simp only [c, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, fkey64Beq_iff_eq, beq_iff_eq] at c
    have ha2 : (resolveKey m y).off = FKey.fev ρ y := by
      simpa [addrEval, addrBaseEval, c.1, c.2, FKey.fev] using h2Ev
    refine ⟨h1Flt, ?_⟩
    simp only [addrEval, addrBaseEval] at h1Ev ⊢
    rw [BitVec.sub_eq_add_neg, ← BitVec.add_assoc, h1Ev, ha2, ← BitVec.sub_eq_add_neg]
  · simp only [c, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem scaleAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffOk ρ next m)
    {arg : FKey i64} (harg : FKey.FLt next arg) (d : BitVec 64) {ak : MemAddrKey}
    (h : scaleAddr m arg d = some ak) :
    addrFLt next ak ∧ addrEval ρ ak = FKey.fev ρ arg * d := by
  obtain ⟨haFlt, haEv⟩ := resolveKey_good hm harg
  dsimp only [scaleAddr] at h
  by_cases cd0 : (d == 0#64) = true
  · simp only [cd0, ↓reduceIte, Option.some.injEq] at h; subst h
    rw [beq_iff_eq.1 cd0]
    exact ⟨⟨trivial, trivial⟩, by simp [addrEval, addrBaseEval, MemAddrKey.const,
      idxKeyEval, FKey.fev]⟩
  simp only [cd0, Bool.false_eq_true, ↓reduceIte] at h
  by_cases cd1 : (d == 1#64) = true
  · simp only [cd1, ↓reduceIte, Option.some.injEq] at h; subst h
    rw [beq_iff_eq.1 cd1]
    exact ⟨haFlt, by rw [haEv, BitVec.mul_one]⟩
  simp only [cd1, Bool.false_eq_true, ↓reduceIte] at h
  have h0 : FKey.fev ρ (Arg.imm 0#64 : FKey i64) = 0#64 := rfl
  by_cases c1 : (fkey64Beq (resolveKey m arg).base (.imm 0#64) &&
      (resolveKey m arg).scale == 0#64) = true
  · simp only [c1, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, fkey64Beq_iff_eq, beq_iff_eq] at c1
    have ha : (resolveKey m arg).off = FKey.fev ρ arg := by
      simpa [addrEval, addrBaseEval, c1.1, c1.2, FKey.fev] using haEv
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    simp only [addrEval, addrBaseEval, MemAddrKey.const, idxKeyEval]
    rw [h0, BitVec.zero_mul, BitVec.add_zero, BitVec.zero_add, ha]
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c2 : fkey64Beq (resolveKey m arg).base (.imm 0#64) = true
  · simp only [c2, ↓reduceIte, Option.some.injEq] at h; subst h
    have hb : (resolveKey m arg).base = .imm 0#64 := fkey64Beq_iff_eq.1 c2
    have ha : idxKeyEval ρ (resolveKey m arg).idx * (resolveKey m arg).scale +
        (resolveKey m arg).off = FKey.fev ρ arg := by
      simpa [addrEval, addrBaseEval, hb, FKey.fev] using haEv
    refine ⟨⟨trivial, haFlt.2⟩, ?_⟩
    simp only [addrEval, addrBaseEval]
    rw [h0, BitVec.zero_add, ← BitVec.mul_assoc, ← BitVec.add_mul, ha]
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c3 : ((resolveKey m arg).scale == 0#64) = true
  · simp only [c3, ↓reduceIte, Option.some.injEq] at h; subst h
    have hs : (resolveKey m arg).scale = 0#64 := beq_iff_eq.1 c3
    have ha : FKey.fev ρ (resolveKey m arg).base + (resolveKey m arg).off = FKey.fev ρ arg := by
      simpa [addrEval, addrBaseEval, hs] using haEv
    obtain ⟨hiFlt, hiEv⟩ := resolveIdx_good hm haFlt.1
    refine ⟨⟨trivial, hiFlt⟩, ?_⟩
    simp only [addrEval, addrBaseEval, hiEv]
    rw [h0, BitVec.zero_add, ← BitVec.add_mul, ha]
  · simp only [c3, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem BaseOffOk.insertAddrOpt {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) (v : Val i64) {o : Option MemAddrKey}
    (ho : ∀ ak, o = some ak → addrFLt next ak ∧ addrEval ρ ak = v) :
    BaseOffOk (fupd ρ next v) (next + 1) (insertAddrOpt next m o) := by
  cases o with
  | none => exact hm.upd_fupd v
  | some ak =>
    obtain ⟨hflt, hev⟩ := ho ak rfl
    exact hm.insert_next v (addrFLt.mono hflt) ((addrEval_fupd v hflt).trans hev)
      (Nat.lt_succ_self next) (fupd_eq ρ next v)

private theorem bv64_shiftLeft_eq_mul_twoPow (x d : BitVec 64) :
    x <<< (d.toNat % 64) = x * BitVec.twoPow 64 (d.toNat % 64) := by
  apply BitVec.eq_of_toNat_eq
  have hs : d.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
  have hpow : 2 ^ (d.toNat % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hs
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_twoPow, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hpow]

private theorem BaseOffOk.stepBaseOff_same {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) {sig ts : List Ty} (code : OpCode sig ts)
    (kargs : Tup FKey sig) (heq : stepBaseOff next m code kargs = m)
    (args₂ : Tup (Arg Val) sig) (P : Tup Val ts → Prop) (hw : code.wp (vals args₂) P) :
    code.wp (vals args₂) (fun xs =>
      P xs ∧
      BaseOffOk (fupdTup ρ next xs) (next + ts.length) (stepBaseOff next m code kargs)) := by
  rw [heq]
  exact OpCode.wp_mono _ _ (fun xs h => ⟨h, hm.upd_fupdTup xs⟩) hw

public theorem stepBaseOff_good (ρ : FEnv) (next : Nat) (m : BaseOffMap)
    (hm : BaseOffOk ρ next m) {sig ts : List Ty} (code : OpCode sig ts)
    (kargs : Tup FKey sig) (hklt : TupFLt next kargs)
    (args₂ : Tup (Arg Val) sig) (hvals : tupFev ρ kargs = vals args₂)
    (P : Tup Val ts → Prop) (hw : code.wp (vals args₂) P) :
    code.wp (vals args₂) (fun xs =>
      P xs ∧
      BaseOffOk (fupdTup ρ next xs) (next + ts.length) (stepBaseOff next m code kargs)) := by
  by_cases h2 : sig = [i64, i64] ∧ ts = [i64]
  · rcases h2 with ⟨rfl, rfl⟩
    rcases kargs with ⟨x, y, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    rcases hklt with ⟨hx, hy, _⟩
    dsimp only [tupFev, vals] at hvals; simp only [Prod.mk.injEq] at hvals
    rcases hvals with ⟨hxa, hyb, _⟩
    by_cases hadd : code = .add i64
    · subst hadd
      simp only [OpCode.wp_add, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2, vals] at hw ⊢
      refine ⟨hw, ?_⟩
      simp only [stepBaseOff, stepBaseOff2]
      simpa [fupdTup] using hm.insertAddrOpt (a₂.val + b₂.val) fun ak hak => by
        obtain ⟨h1, h2⟩ := addAddr_good hm hx hy hak; exact ⟨h1, by rw [h2, hxa, hyb]⟩
    · by_cases hsub : code = .sub i64
      · subst hsub
        simp only [OpCode.wp_sub, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
          vals] at hw ⊢
        refine ⟨hw, ?_⟩
        simp only [stepBaseOff, stepBaseOff2]
        simpa [fupdTup] using hm.insertAddrOpt (a₂.val - b₂.val) fun ak hak => by
          obtain ⟨h1, h2⟩ := subAddr_good hm hx hy hak; exact ⟨h1, by rw [h2, hxa, hyb]⟩
      · by_cases hmul : code = .mul i64
        · subst hmul
          simp only [OpCode.wp_mul, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
            vals] at hw ⊢
          refine ⟨hw, ?_⟩
          cases y with
          | imm d =>
            simp only [stepBaseOff, stepBaseOff2]
            simpa [fupdTup] using hm.insertAddrOpt (a₂.val * b₂.val) fun ak hak => by
              obtain ⟨h1, h2⟩ := scaleAddr_good hm hx d hak
              exact ⟨h1, by rw [h2, hxa, ← hyb]; rfl⟩
          | var v =>
            cases x with
            | imm d =>
              simp only [stepBaseOff, stepBaseOff2]
              simpa [fupdTup] using hm.insertAddrOpt (a₂.val * b₂.val) fun ak hak => by
                obtain ⟨h1, h2⟩ := scaleAddr_good hm hy d hak
                exact ⟨h1, by rw [h2, hyb, ← hxa]; exact BitVec.mul_comm _ _⟩
            | var v' =>
              simp only [stepBaseOff, stepBaseOff2, insertAddrOpt]
              simpa [fupdTup] using hm.upd_fupd (a₂.val * b₂.val)
        · by_cases hshl : code = .shl i64
          · subst hshl
            simp only [OpCode.wp_shl, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
              vals] at hw ⊢
            refine ⟨hw, ?_⟩
            cases y with
            | imm d =>
              simp only [stepBaseOff, stepBaseOff2]
              simpa [fupdTup] using
                hm.insertAddrOpt (a₂.val <<< (b₂.val.toNat % 64)) fun ak hak => by
                  obtain ⟨h1, h2⟩ := scaleAddr_good hm hx (BitVec.twoPow 64 (d.toNat % 64)) hak
                  exact ⟨h1, by rw [h2, hxa, bv64_shiftLeft_eq_mul_twoPow, ← hyb]; rfl⟩
            | var _ =>
              simp only [stepBaseOff, stepBaseOff2]
              simpa [fupdTup] using hm.upd_fupd _
          · exact hm.stepBaseOff_same code _
              (by simp [stepBaseOff, stepBaseOff2, hadd, hsub, hmul, hshl]) (a₂, b₂, ()) P hw
  · by_cases h1 : sig = [i64] ∧ ts = [i64]
    · rcases h1 with ⟨rfl, rfl⟩
      rcases kargs with ⟨x, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
      rcases hklt with ⟨hx, _⟩
      dsimp only [tupFev, vals] at hvals; simp only [Prod.mk.injEq] at hvals
      by_cases hcopy : code = .copy i64
      · subst hcopy
        obtain ⟨hakFlt, hakEv, hiFlt, hiEv⟩ := resolveEntry_good hm hx
        dsimp only [vals] at hw ⊢; simp only [OpCode.wp_copy] at hw ⊢
        simp only [stepBaseOff]
        exact ⟨hw, hm.insert_old _ hakFlt (hakEv.trans hvals.1) hiFlt (hiEv.trans hvals.1)⟩
      · exact hm.stepBaseOff_same code _ (by simp [stepBaseOff, hcopy]) (a₂, ()) P hw
    · by_cases h32 : sig = [.bits 32] ∧ ts = [i64]
      · rcases h32 with ⟨rfl, rfl⟩
        rcases kargs with ⟨x, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
        rcases hklt with ⟨hx, _⟩
        dsimp only [tupFev, vals] at hvals; simp only [Prod.mk.injEq] at hvals
        have insIdx (v : Val i64) (ik : IdxKey) (hif : idxKeyFLt (next + 1) ik)
            (hie : idxKeyEval (fupd ρ next v) ik = v) :=
          hm.insert_next v (e := ⟨.var next, ik⟩) ⟨Nat.lt_succ_self next, trivial⟩
            (by simp [addrEval, addrBaseEval, MemAddrKey.var,
              idxKeyEval, FKey.fev, fupd_eq]) hif hie
        by_cases hz : code = .zext 32 64
        · subst hz
          dsimp only [vals] at hw ⊢; simp only [OpCode.wp_zext] at hw ⊢
          simp only [stepBaseOff]
          exact ⟨hw.1, hw.2,
            insIdx _ _ hx.mono (by simp [idxKeyEval, FKey.fev_fupd _ hx, hvals.1])⟩
        · by_cases hsx : code = .sext 32 64
          · subst hsx
            dsimp only [vals] at hw ⊢; simp only [OpCode.wp_sext] at hw ⊢
            simp only [stepBaseOff]
            exact ⟨hw.1, hw.2,
              insIdx _ _ hx.mono (by simp [idxKeyEval, FKey.fev_fupd _ hx, hvals.1])⟩
          · exact hm.stepBaseOff_same code _ (by simp [stepBaseOff, hz, hsx]) (a₂, ()) P hw
      · have heq : stepBaseOff next m code kargs = m := by
          dsimp only [stepBaseOff]
          split
          · split
            · rename_i hs ht; exact absurd ⟨hs, ht⟩ h2
            · rfl
          · split
            · split
              · rename_i _ hs ht; exact absurd ⟨hs, ht⟩ h1
              · rfl
            · split
              · split
                · rename_i _ _ hs ht; exact absurd ⟨hs, ht⟩ h32
                · rfl
              · rfl
        exact hm.stepBaseOff_same code kargs heq args₂ P hw

/-! ## 2c. `GatherMapOk`, `computeLetGather_sound`, and `matchGather_sound` -/

@[expose] public def ByteTermMem (ρ : FEnv) (mem : Mem 64) (t : ByteTerm) (b : BitVec 8) : Prop :=
  addrEval ρ t.ak = FKey.fev ρ t.ptrArg ∧ loadVal mem (.bits 8) (addrEval ρ t.ak) = some b

@[expose] public def TermsVal (ρ : FEnv) (mem : Mem 64) (inD n : Nat) (ts : List ByteTerm)
    (v : BitVec n) : Prop :=
  (∀ t ∈ ts, 8 * (t.pos + 1) ≤ n ∧ addrFLt inD t.ak ∧ FKey.FLt inD t.ptrArg ∧
    ∃ b : BitVec 8, ByteTermMem ρ mem t b) ∧
  (∀ i, i < n →
    match ts.find? (fun t => t.pos == i / 8) with
    | none => v.getLsbD i = false
    | some t => ∃ b : BitVec 8, ByteTermMem ρ mem t b ∧ v.getLsbD i = b.getLsbD (i % 8))

@[expose] public def GatherMapOk (ρ : FEnv) (mem : Mem 64) (inD : Nat)
    (gm : Trie GatherEntry) : Prop :=
  ∀ lvl ge, gm.find? lvl = some ge →
    lvl < inD ∧ TermsVal ρ mem inD ge.bits ge.terms (ρ (.bits ge.bits) lvl)

public theorem GatherMapOk.empty (ρ : FEnv) (mem : Mem 64) (inD : Nat) :
    GatherMapOk ρ mem inD .empty :=
  fun _ _ h => by simp [Trie.find?] at h

private theorem ByteTermMem.fupd {ρ : FEnv} {mem : Mem 64} {inD : Nat} {u : Ty} (v : Val u)
    {t : ByteTerm} {b : BitVec 8} (hak : addrFLt inD t.ak) (hptr : FKey.FLt inD t.ptrArg)
    (hm : ByteTermMem ρ mem t b) : ByteTermMem (fupd ρ inD v) mem t b := by
  refine ⟨?_, ?_⟩
  · rw [addrEval_fupd v hak, FKey.fev_fupd v hptr, hm.1]
  · rw [addrEval_fupd v hak]; exact hm.2

private theorem ByteTermMem.fupdTup {ρ : FEnv} {mem : Mem 64} {inD : Nat} {ts : List Ty}
    (xs : Tup Val ts) {t : ByteTerm} {b : BitVec 8}
    (hak : addrFLt inD t.ak) (hptr : FKey.FLt inD t.ptrArg)
    (hm : ByteTermMem ρ mem t b) : ByteTermMem (fupdTup ρ inD xs) mem t b := by
  refine ⟨?_, ?_⟩
  · rw [addrEval_fupdTup xs hak, FKey.fev_fupdTup xs hptr, hm.1]
  · rw [addrEval_fupdTup xs hak]; exact hm.2

private theorem TermsVal.fupd {ρ : FEnv} {mem : Mem 64} {inD n : Nat} {u : Ty} (v : Val u)
    {ts : List ByteTerm} {vn : BitVec n} (ht : TermsVal ρ mem inD n ts vn) :
    TermsVal (fupd ρ inD v) mem (inD + 1) n ts vn := by
  refine ⟨fun t htmem => ?_, fun i hi => ?_⟩
  · obtain ⟨h1, h2, h3, b, hb⟩ := ht.1 t htmem
    exact ⟨h1, addrFLt.mono h2, h3.mono, b, hb.fupd v h2 h3⟩
  · have hi' := ht.2 i hi
    cases hfind : ts.find? (fun t => t.pos == i / 8) with
    | none => rw [hfind] at hi'; exact hi'
    | some t =>
      rw [hfind] at hi'
      obtain ⟨b, hb, hbit⟩ := hi'
      have htmem := ht.1 t (List.mem_of_find?_eq_some hfind)
      exact ⟨b, hb.fupd v htmem.2.1 htmem.2.2.1, hbit⟩

private theorem TermsVal.fupdTup {ρ : FEnv} {mem : Mem 64} {inD n : Nat} {tsTy : List Ty}
    (xs : Tup Val tsTy) {ts : List ByteTerm} {vn : BitVec n} (ht : TermsVal ρ mem inD n ts vn) :
    TermsVal (fupdTup ρ inD xs) mem (inD + tsTy.length) n ts vn := by
  refine ⟨fun t htmem => ?_, fun i hi => ?_⟩
  · obtain ⟨h1, h2, h3, b, hb⟩ := ht.1 t htmem
    exact ⟨h1, addrFLt.le (Nat.le_add_right _ _) h2, h3.le (Nat.le_add_right _ _), b,
      hb.fupdTup xs h2 h3⟩
  · have hi' := ht.2 i hi
    cases hfind : ts.find? (fun t => t.pos == i / 8) with
    | none => rw [hfind] at hi'; exact hi'
    | some t =>
      rw [hfind] at hi'
      obtain ⟨b, hb, hbit⟩ := hi'
      have htmem := ht.1 t (List.mem_of_find?_eq_some hfind)
      exact ⟨b, hb.fupdTup xs htmem.2.1 htmem.2.2.1, hbit⟩

public theorem GatherMapOk.upd_fupd {ρ : FEnv} {mem : Mem 64} {inD : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapOk ρ mem inD gm) {u : Ty} (v : Val u) :
    GatherMapOk (fupd ρ inD v) mem (inD + 1) gm := by
  intro lvl ge hfind
  obtain ⟨hlt, ht⟩ := hgm lvl ge hfind
  refine ⟨by omega, ?_⟩
  rw [fupd_ne ρ v (by omega)]
  exact ht.fupd v

public theorem GatherMapOk.upd_fupdTup {ρ : FEnv} {mem : Mem 64} {inD : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapOk ρ mem inD gm) {ts : List Ty} (xs : Tup Val ts) :
    GatherMapOk (fupdTup ρ inD xs) mem (inD + ts.length) gm := by
  intro lvl ge hfind
  obtain ⟨hlt, ht⟩ := hgm lvl ge hfind
  refine ⟨by omega, ?_⟩
  rw [fupdTup_lt ρ xs hlt]
  exact ht.fupdTup xs

public theorem GatherMapOk.insert_next {ρ : FEnv} {mem : Mem 64} {inD : Nat}
    {gm : Trie GatherEntry} (hgm : GatherMapOk ρ mem inD gm)
    {ge : GatherEntry} (v : Val (.bits ge.bits))
    (ht : TermsVal ρ mem inD ge.bits ge.terms v) :
    GatherMapOk (fupd ρ inD v) mem (inD + 1) (gm.insert inD ge) := by
  intro lvl ge' hfind
  by_cases heql : lvl = inD
  · subst heql
    rw [Trie.find?_insert_self] at hfind
    cases hfind
    refine ⟨Nat.lt_succ_self _, ?_⟩
    rw [fupd_eq]
    exact ht.fupd v
  · rw [Trie.find?_insert_ne _ _ heql] at hfind
    exact (hgm.upd_fupd v) lvl ge' hfind

private theorem resolveGatherArg_sound {Γ : List Ty} {inVs : List ((t : Ty) × Val t)}
    {ρ : FEnv} {mem : Mem 64} {inD n : Nat} {gm : Trie GatherEntry}
    (hΓ : CtxTypes Γ inVs) (hρ : EnvFEnv ρ inD inVs) (hgm : GatherMapOk ρ mem inD gm)
    {a : Arg K (.bits n)} {av : Arg Val (.bits n)} {ts : List ByteTerm}
    (hc : checkArg Γ (.bits n) a = true) (hda : denoteArg inVs a = some av)
    (hr : resolveGatherArg gm inD n a = some ts) :
    TermsVal ρ mem inD n ts av.val := by
  cases a with
  | imm c =>
    dsimp only [resolveGatherArg] at hr
    split at hr
    · next h0 =>
      simp only [beq_iff_eq] at h0
      simp only [Option.some.injEq] at hr
      subst hr; subst h0
      simp only [denoteArg, Option.some.injEq] at hda; subst hda
      dsimp only [TermsVal]
      refine ⟨(fun _ h => nomatch h), ?_⟩
      intro i hi
      simp [List.find?]
    · cases hr
  | var idx =>
    obtain ⟨v, hget, _⟩ := ctxTypes_listGet? hΓ (checkArg_eq_true_iff.mp hc)
    have hlk : lookupV inVs (.bits n) idx = some v := by
      simp [lookupV, hget, PassFlatKit.castTy_self]
    simp only [denoteArg, hlk, Option.some.injEq] at hda; subst hda
    obtain ⟨hlt, hρv⟩ := hρ.2 (.bits n) idx v hlk
    dsimp only [resolveGatherArg] at hr
    cases hf : gm.find? (inD - 1 - idx) with
    | none => rw [hf] at hr; cases hr
    | some ge =>
      rw [hf] at hr; dsimp only at hr
      split at hr
      · next hbits =>
        simp only [beq_iff_eq] at hbits
        simp only [Option.some.injEq] at hr
        subst hr
        obtain ⟨_, htv⟩ := hgm _ _ hf
        cases ge with
        | mk bits terms =>
          dsimp only at hbits htv
          subst hbits
          simpa [hρv] using htv
      · cases hr

private theorem find?_filter_of_forall {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x, p x = true → q x = true) → (l.filter q).find? p = l.find? p
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter_cons]
    cases hqx : q x with
    | true =>
      simp only [ite_true, List.find?_cons]
      cases p x <;> simp [find?_filter_of_forall p q xs h]
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.find?_cons]
      have hpx : p x = false := by
        cases hp : p x with
        | false => rfl
        | true => exfalso; exact Bool.false_ne_true (hqx.symm.trans (h x hp))
      rw [hpx]
      exact find?_filter_of_forall p q xs h

private theorem bv_getLsbD_of_ge {m : Nat} (x : BitVec m) {i : Nat} (h : m ≤ i) :
    x.getLsbD i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))

private theorem find?_map_shiftPos (k p : Nat) :
    ∀ (ts : List ByteTerm),
      (ts.map fun t => { t with pos := t.pos + k }).find? (fun t => t.pos == p) =
        (if k ≤ p then ts.find? (fun t => t.pos == p - k) else none).map
          (fun t => { t with pos := t.pos + k })
  | [] => by split <;> rfl
  | t :: ts => by
    simp only [List.map_cons, List.find?_cons]
    by_cases hk : k ≤ p
    · simp only [hk, ite_true]
      have heq : (t.pos + k == p) = (t.pos == p - k) := by
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
      rw [heq]
      cases h1 : t.pos == p - k with
      | true => rfl
      | false =>
        have hih := find?_map_shiftPos k p ts
        simp only [hk, ite_true] at hih
        exact hih
    · have hne : (t.pos + k == p) = false := beq_false_of_ne (by omega)
      simp only [hk, ite_false, hne]
      have hih := find?_map_shiftPos k p ts
      simp only [hk, ite_false, Option.map_none] at hih
      exact hih

private theorem getLsbD_byteMaskFF {n : Nat} {c : BitVec n} {p r : Nat}
    (hr : r < 8) (hn : 8 * (p + 1) ≤ n)
    (hm : ((c >>> (8 * p)) &&& BitVec.ofNat n 255) == BitVec.ofNat n 255) :
    c.getLsbD (8 * p + r) = true := by
  simp only [beq_iff_eq] at hm
  have hget := congrArg (fun bv => bv.getLsbD r) hm
  have hir : r < n := by omega
  have h255 : (BitVec.ofNat n 255).getLsbD r = true := by
    rw [BitVec.getLsbD_ofNat, decide_eq_true hir, Bool.true_and]
    have hdec : ∀ r' : Nat, r' < 8 → (255 : Nat).testBit r' = true := by decide
    exact hdec r hr
  rw [BitVec.getLsbD_and, h255, Bool.and_true] at hget
  rw [BitVec.getLsbD_ushiftRight, Nat.add_comm] at hget
  rw [Nat.add_comm r (8 * p)] at hget
  exact hget

private theorem find?_none_of_lt {ts : List ByteTerm} {p : Nat}
    (h : ∀ t ∈ ts, t.pos < p) : ts.find? (fun t => t.pos == p) = none := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hne : (t.pos == p) = false := by
      simp only [beq_eq_false_iff_ne]
      exact Nat.ne_of_lt (h t List.mem_cons_self)
    simp only [List.find?_cons, hne]
    exact ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))

private theorem mem_pos_of_find? {ts : List ByteTerm} {p : Nat} {t : ByteTerm}
    (h : ts.find? (fun t => t.pos == p) = some t) : t ∈ ts ∧ t.pos = p := by
  induction ts with
  | nil => cases h
  | cons x xs ih =>
    dsimp only [List.find?] at h
    cases hx : (x.pos == p) with
    | true => rw [hx] at h; cases h; exact ⟨List.mem_cons_self, beq_iff_eq.1 hx⟩
    | false =>
      rw [hx] at h
      obtain ⟨hm, hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hp⟩

private theorem disjointBytePos_not_both {tsA tsB : List ByteTerm}
    (hdj : disjointBytePos tsA tsB = true) {p : Nat}
    {ta tb : ByteTerm} (ha : tsA.find? (fun t => t.pos == p) = some ta)
    (hb : tsB.find? (fun t => t.pos == p) = some tb) : False := by
  obtain ⟨hma, hpa⟩ := mem_pos_of_find? ha
  obtain ⟨hmb, hpb⟩ := mem_pos_of_find? hb
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 hdj ta hma) tb hmb
  simp only [bne_iff_ne, ne_eq] at h1
  exact h1 (hpa.trans hpb.symm)

public theorem computeLetGather_sound {Γ : List Ty} {inVs : List ((t : Ty) × Val t)}
    {ρ : FEnv} {mem : Mem 64} {inD : Nat} {gm : Trie GatherEntry}
    (hΓ : CtxTypes Γ inVs) (hρ : EnvFEnv ρ inD inVs) (hgm : GatherMapOk ρ mem inD gm)
    {as ts : List Ty} (code : OpCode as ts) (args : Tup (Arg K) as) (avs : Tup (Arg Val) as)
    {ge : GatherEntry} (hca : checkArgs Γ args = true) (hda : denoteArgs inVs args = some avs)
    (hc : computeLetGather gm inD code args = some ge) :
    ∃ (h : ts = [.bits ge.bits]) (res : BitVec ge.bits),
      (∀ P : Tup Val ts → Prop, OpCode.wp code (vals avs) P ↔ P (h.symm ▸ (res, ()))) ∧
      TermsVal ρ mem inD ge.bits ge.terms res := by
  cases code with
  | copy t =>
    cases t <;> dsimp only [computeLetGather] at hc <;> try contradiction
    rename_i n
    rcases args with ⟨a, ⟨⟩⟩
    simp only [checkArgs, Bool.and_true] at hca
    dsimp only [denoteArgs] at hda
    cases hda1 : denoteArg inVs a with
    | none => rw [hda1] at hda; cases hda
    | some av =>
      rw [hda1] at hda; cases hda
      cases hr : resolveGatherArg gm inD n a with
      | none => rw [hr] at hc; cases hc
      | some ts' =>
        rw [hr] at hc; cases hc
        dsimp only
        refine ⟨rfl, av.val, fun P => ?_, resolveGatherArg_sound hΓ hρ hgm hca hda1 hr⟩
        dsimp only [vals]; simp only [OpCode.wp_copy]
  | zext m n =>
    dsimp only [computeLetGather] at hc
    rcases args with ⟨a, ⟨⟩⟩
    split at hc <;> try contradiction
    rename_i hmn
    simp only [checkArgs, Bool.and_true] at hca
    dsimp only [denoteArgs] at hda
    cases hda1 : denoteArg inVs a with
    | none => rw [hda1] at hda; cases hda
    | some av =>
      rw [hda1] at hda; cases hda
      cases hr : resolveGatherArg gm inD m a with
      | none => rw [hr] at hc; cases hc
      | some ts' =>
        rw [hr] at hc; cases hc
        dsimp only
        have ht := resolveGatherArg_sound hΓ hρ hgm hca hda1 hr
        refine ⟨rfl, av.val.setWidth n, fun P => ?_, fun t htmem => ?_, fun i hi => ?_⟩
        · dsimp only [vals]; simp only [OpCode.wp_zext, hmn, true_and]
        · obtain ⟨h1, h2, h3, h4⟩ := ht.1 t htmem
          exact ⟨by omega, h2, h3, h4⟩
        · rw [BitVec.getLsbD_setWidth]
          simp only [decide_eq_true hi, Bool.true_and]
          by_cases him : i < m
          · exact ht.2 i him
          · have hlt : ∀ t ∈ ts', t.pos < i / 8 := fun t htmem => by
              have hle := (ht.1 t htmem).1
              omega
            rw [find?_none_of_lt hlt]
            exact bv_getLsbD_of_ge av.val (by omega)
  | trunc m n =>
    dsimp only [computeLetGather] at hc
    rcases args with ⟨a, ⟨⟩⟩
    split at hc <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    simp only [checkArgs, Bool.and_true] at hca
    dsimp only [denoteArgs] at hda
    cases hda1 : denoteArg inVs a with
    | none => rw [hda1] at hda; cases hda
    | some av =>
      rw [hda1] at hda; cases hda
      cases hr : resolveGatherArg gm inD m a with
      | none => rw [hr] at hc; cases hc
      | some ts' =>
        rw [hr] at hc; dsimp only at hc
        split at hc <;> try contradiction
        cases hc
        dsimp only
        have ht := resolveGatherArg_sound hΓ hρ hgm hca hda1 hr
        refine ⟨rfl, av.val.setWidth n, fun P => ?_, fun t htmem => ?_, fun i hi => ?_⟩
        · dsimp only [vals]; simp only [OpCode.wp_trunc, hcond.1, true_and]
        · simp only [List.mem_filter, decide_eq_true_eq] at htmem
          obtain ⟨_, h2, h3, h4⟩ := ht.1 t htmem.1
          exact ⟨htmem.2, h2, h3, h4⟩
        · rw [BitVec.getLsbD_setWidth]
          simp only [decide_eq_true hi, Bool.true_and]
          have hff : (ts'.filter fun t => decide (8 * (t.pos + 1) ≤ n)).find?
              (fun t => t.pos == i / 8) = ts'.find? (fun t => t.pos == i / 8) := by
            apply find?_filter_of_forall
            intro t hp
            simp only [beq_iff_eq] at hp
            simp only [decide_eq_true_eq]
            omega
          rw [hff]
          exact ht.2 i (by omega)
  | shl t =>
    cases t <;> dsimp only [computeLetGather] at hc <;> try contradiction
    rename_i n
    rcases args with ⟨a, b, ⟨⟩⟩
    cases b with
    | var _ => cases hc
    | imm c =>
      dsimp only at hc
      split at hc <;> try contradiction
      rename_i hn0
      split at hc <;> try contradiction
      rename_i hmod8
      simp only [beq_iff_eq] at hmod8
      simp only [checkArgs, Bool.and_true, Bool.and_eq_true] at hca
      dsimp only [denoteArgs] at hda
      cases hda1 : denoteArg inVs a with
      | none => rw [hda1] at hda; cases hda
      | some av =>
        rw [hda1] at hda; dsimp only [denoteArg] at hda; cases hda
        cases hr : resolveGatherArg gm inD n a with
        | none => rw [hr] at hc; cases hc
        | some ts' =>
          rw [hr] at hc; dsimp only at hc
          split at hc <;> try contradiction
          rename_i hall
          cases hc
          dsimp only
          have ht := resolveGatherArg_sound hΓ hρ hgm hca.1 hda1 hr
          let sh := c.toNat % n
          let k := sh / 8
          have hsh8k : 8 * k = sh := by omega
          refine ⟨rfl, av.val <<< sh, fun P => ?_, fun t htmem => ?_, fun i hi => ?_⟩
          · dsimp only [vals, Arg.val]
            rw [OpCode.wp_shl]
            have hfloat : (Ty.bits n).hasFloat = false := rfl
            simp only [hfloat, Bool.false_eq_true, ↓reduceIte, lift2]
            rfl
          · simp only [List.mem_map] at htmem
            obtain ⟨t0, ht0, rfl⟩ := htmem
            have hbnd := List.all_eq_true.1 hall t0 ht0
            obtain ⟨_, h2, h3, h4⟩ := ht.1 t0 ht0
            exact ⟨of_decide_eq_true hbnd, h2, h3, h4⟩
          · rw [BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and,
              find?_map_shiftPos k (i / 8) ts']
            by_cases hlt : i < sh
            · have hkdiv : ¬ k ≤ i / 8 := by omega
              simp only [hlt, decide_true, Bool.not_true, Bool.false_and, hkdiv, ite_false,
                Option.map_none]
            · have hkdiv : k ≤ i / 8 := by omega
              simp only [hlt, decide_false, Bool.not_false, Bool.true_and, hkdiv, ite_true]
              have hsub : i - sh < n := by omega
              have hdiv : i / 8 - k = (i - sh) / 8 := by omega
              have hmod : i % 8 = (i - sh) % 8 := by omega
              rw [hdiv]
              have ht' := ht.2 (i - sh) hsub
              cases hfind : ts'.find? (fun t => t.pos == (i - sh) / 8) with
              | none =>
                rw [hfind] at ht'
                simp only [Option.map_none]
                exact ht'
              | some t0 =>
                rw [hfind] at ht'
                simp only [Option.map_some]
                obtain ⟨b, hb, hbit⟩ := ht'
                exact ⟨b, hb, by rw [hbit, hmod]⟩
  | and t =>
    cases t <;> dsimp only [computeLetGather] at hc <;> try contradiction
    rename_i n
    rcases args with ⟨a, b, ⟨⟩⟩
    cases b with
    | imm c =>
      dsimp only at hc
      simp only [checkArgs, Bool.and_true, Bool.and_eq_true] at hca
      dsimp only [denoteArgs] at hda
      cases hda1 : denoteArg inVs a with
      | none => rw [hda1] at hda; cases hda
      | some av =>
        rw [hda1] at hda; dsimp only [denoteArg] at hda; cases hda
        cases hr : resolveGatherArg gm inD n a with
        | none => rw [hr] at hc; cases hc
        | some ts' =>
          rw [hr] at hc; dsimp only at hc
          split at hc <;> try contradiction
          rename_i hmask
          cases hc
          dsimp only
          have ht := resolveGatherArg_sound hΓ hρ hgm hca.1 hda1 hr
          refine ⟨rfl, av.val &&& c, fun P => ?_, ht.1, fun i hi => ?_⟩
          · dsimp only [vals, Arg.val]
            rw [OpCode.wp_and]
            simp only [lift2]
          · rw [BitVec.getLsbD_and]
            have ht' := ht.2 i hi
            cases hfind : ts'.find? (fun t => t.pos == i / 8) with
            | none => rw [hfind] at ht'; simp [ht']
            | some t0 =>
              rw [hfind] at ht'
              obtain ⟨b, hb, hbit⟩ := ht'
              have hpos : t0.pos = i / 8 := (mem_pos_of_find? hfind).2
              have htmem := (ht.1 t0 (mem_pos_of_find? hfind).1).1
              have hall := List.all_eq_true.1 hmask t0 (mem_pos_of_find? hfind).1
              have hcbit : c.getLsbD (8 * t0.pos + i % 8) = true :=
                getLsbD_byteMaskFF (Nat.mod_lt _ (by omega)) htmem hall
              have hieq : 8 * t0.pos + i % 8 = i := by omega
              rw [hieq] at hcbit
              exact ⟨b, hb, by simp [hbit, hcbit]⟩
    | var idx =>
      cases a with
      | var _ => cases hc
      | imm c =>
        dsimp only at hc
        simp only [checkArgs, Bool.and_true, Bool.and_eq_true] at hca
        dsimp only [denoteArgs] at hda
        cases hdb : denoteArg inVs (.var idx) with
        | none => rw [hdb] at hda; cases hda
        | some bv =>
          rw [hdb] at hda; dsimp only [denoteArg] at hda; cases hda
          cases hr : resolveGatherArg gm inD n (.var idx) with
          | none => rw [hr] at hc; cases hc
          | some ts' =>
            rw [hr] at hc; dsimp only at hc
            split at hc <;> try contradiction
            rename_i hmask
            cases hc
            dsimp only
            have ht := resolveGatherArg_sound hΓ hρ hgm hca.2 hdb hr
            refine ⟨rfl, c &&& bv.val, fun P => ?_, ht.1, fun i hi => ?_⟩
            · dsimp only [vals, Arg.val]
              rw [OpCode.wp_and]
              simp only [lift2]
            · rw [BitVec.getLsbD_and]
              have ht' := ht.2 i hi
              cases hfind : ts'.find? (fun t => t.pos == i / 8) with
              | none => rw [hfind] at ht'; simp [ht']
              | some t0 =>
                rw [hfind] at ht'
                obtain ⟨b, hb, hbit⟩ := ht'
                have hpos : t0.pos = i / 8 := (mem_pos_of_find? hfind).2
                have htmem := (ht.1 t0 (mem_pos_of_find? hfind).1).1
                have hall := List.all_eq_true.1 hmask t0 (mem_pos_of_find? hfind).1
                have hcbit : c.getLsbD (8 * t0.pos + i % 8) = true :=
                  getLsbD_byteMaskFF (Nat.mod_lt _ (by omega)) htmem hall
                have hieq : 8 * t0.pos + i % 8 = i := by omega
                rw [hieq] at hcbit
                exact ⟨b, hb, by simp [hbit, hcbit]⟩
  | or t =>
    cases t <;> dsimp only [computeLetGather] at hc <;> try contradiction
    rename_i n
    rcases args with ⟨a, b, ⟨⟩⟩
    simp only [checkArgs, Bool.and_true, Bool.and_eq_true] at hca
    dsimp only [denoteArgs] at hda
    cases hda1 : denoteArg inVs a <;> cases hdb1 : denoteArg inVs b <;>
      rw [hda1, hdb1] at hda <;> dsimp only at hda <;> try contradiction
    cases hda
    rename_i av bv
    cases hra : resolveGatherArg gm inD n a <;> cases hrb : resolveGatherArg gm inD n b <;>
      rw [hra, hrb] at hc <;> dsimp only at hc <;> try contradiction
    rename_i tsA tsB
    split at hc <;> try contradiction
    rename_i hdj
    cases hc
    dsimp only
    have htA := resolveGatherArg_sound hΓ hρ hgm hca.1 hda1 hra
    have htB := resolveGatherArg_sound hΓ hρ hgm hca.2 hdb1 hrb
    refine ⟨rfl, av.val ||| bv.val, fun P => ?_, fun t htmem => ?_, fun i hi => ?_⟩
    · dsimp only [vals]
      rw [OpCode.wp_or]
      simp only [lift2]
    · rcases List.mem_append.1 htmem with htmem | htmem
      · exact htA.1 t htmem
      · exact htB.1 t htmem
    · rw [BitVec.getLsbD_or, List.find?_append]
      have hA := htA.2 i hi
      have hB := htB.2 i hi
      cases hfa : tsA.find? (fun t => t.pos == i / 8) with
      | none =>
        rw [hfa] at hA
        dsimp only [Option.or]
        cases hfb : tsB.find? (fun t => t.pos == i / 8) with
        | none => rw [hfb] at hB; simp [hA, hB]
        | some tb =>
          rw [hfb] at hB
          obtain ⟨b, hb, hbit⟩ := hB
          exact ⟨b, hb, by simp [hA, hbit]⟩
      | some ta =>
        rw [hfa] at hA
        obtain ⟨b, hb, hbit⟩ := hA
        dsimp only [Option.or]
        cases hfb : tsB.find? (fun t => t.pos == i / 8) with
        | none => rw [hfb] at hB; exact ⟨b, hb, by simp [hB, hbit]⟩
        | some tb => exact absurd (disjointBytePos_not_both hdj hfa hfb) False.elim
  | add t =>
    cases t <;> dsimp only [computeLetGather] at hc <;> try contradiction
    rename_i n
    rcases args with ⟨a, b, ⟨⟩⟩
    simp only [checkArgs, Bool.and_true, Bool.and_eq_true] at hca
    dsimp only [denoteArgs] at hda
    cases hda1 : denoteArg inVs a <;> cases hdb1 : denoteArg inVs b <;>
      rw [hda1, hdb1] at hda <;> dsimp only at hda <;> try contradiction
    cases hda
    rename_i av bv
    cases hra : resolveGatherArg gm inD n a <;> cases hrb : resolveGatherArg gm inD n b <;>
      rw [hra, hrb] at hc <;> dsimp only at hc <;> try contradiction
    rename_i tsA tsB
    split at hc <;> try contradiction
    rename_i hdj
    cases hc
    dsimp only
    have htA := resolveGatherArg_sound hΓ hρ hgm hca.1 hda1 hra
    have htB := resolveGatherArg_sound hΓ hρ hgm hca.2 hdb1 hrb
    have hdisj : ∀ i, i < n → !(av.val.getLsbD i && bv.val.getLsbD i) = true := by
      intro i hi
      have hA := htA.2 i hi
      have hB := htB.2 i hi
      cases hfa : tsA.find? (fun t => t.pos == i / 8) with
      | none => rw [hfa] at hA; simp [hA]
      | some ta =>
        cases hfb : tsB.find? (fun t => t.pos == i / 8) with
        | none => rw [hfb] at hB; simp [hB]
        | some tb => exact absurd (disjointBytePos_not_both hdj hfa hfb) False.elim
    refine ⟨rfl, av.val + bv.val, fun P => ?_, fun t htmem => ?_, fun i hi => ?_⟩
    · dsimp only [vals]
      rw [OpCode.wp_add]
      have hfloat : (Ty.bits n).hasFloat = false := rfl
      simp only [hfloat, Bool.false_eq_true, ↓reduceIte, lift2]
    · rcases List.mem_append.1 htmem with htmem | htmem
      · exact htA.1 t htmem
      · exact htB.1 t htmem
    · rw [add_eq_or_of_getLsbD_disjoint av.val bv.val hdisj,
        BitVec.getLsbD_or, List.find?_append]
      have hA := htA.2 i hi
      have hB := htB.2 i hi
      cases hfa : tsA.find? (fun t => t.pos == i / 8) with
      | none =>
        rw [hfa] at hA
        dsimp only [Option.or]
        cases hfb : tsB.find? (fun t => t.pos == i / 8) with
        | none => rw [hfb] at hB; simp [hA, hB]
        | some tb =>
          rw [hfb] at hB
          obtain ⟨b, hb, hbit⟩ := hB
          exact ⟨b, hb, by simp [hA, hbit]⟩
      | some ta =>
        rw [hfa] at hA
        obtain ⟨b, hb, hbit⟩ := hA
        dsimp only [Option.or]
        cases hfb : tsB.find? (fun t => t.pos == i / 8) with
        | none => rw [hfb] at hB; exact ⟨b, hb, by simp [hB, hbit]⟩
        | some tb => exact absurd (disjointBytePos_not_both hdj hfa hfb) False.elim
  | _ => cases hc

public theorem matchGather_sound {ρ : FEnv} {mem : Mem 64} {inD n : Nat}
    {ge : GatherEntry} (hbits : ge.bits = n) {v : BitVec n}
    (htv : TermsVal ρ mem inD n ge.terms (hbits ▸ v))
    {kBytes : Nat} {ptrKey : FKey i64} (hm : matchGather? ge = some (kBytes, ptrKey)) :
    8 * kBytes ≤ n ∧
    ∃ w : BitVec (8 * kBytes),
      loadVal mem (.bits (8 * kBytes)) (FKey.fev ρ ptrKey) = some w ∧
      (∀ heq : 8 * kBytes = n, heq ▸ w = v) ∧
      w.setWidth n = v := by
  dsimp only [matchGather?] at hm
  split at hm <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  cases hf0 : ge.terms.find? (fun t => t.pos == 0) with
  | none => rw [hf0] at hm; cases hm
  | some t0 =>
    rw [hf0] at hm; dsimp only at hm
    split at hm <;> try contradiction
    rename_i hrange
    cases hm
    have hklt : 8 * ge.terms.length ≤ n := hbits ▸ hcond.1.2
    refine ⟨hklt, ?_⟩
    have ht0mem := (mem_pos_of_find? hf0).1
    have ⟨_, _, _, b0, hbm0⟩ := htv.1 t0 ht0mem
    have ha0 : addrEval ρ t0.ak = FKey.fev ρ t0.ptrArg := hbm0.1
    let a0 := FKey.fev ρ t0.ptrArg
    have hbytes : ∀ j, j < ge.terms.length →
        ∃ b : BitVec 8, loadVal mem (.bits 8) (a0 + BitVec.ofNat 64 j) = some b := by
      intro j hj
      have hjr := List.all_eq_true.1 hrange j (List.mem_range.2 hj)
      cases hfj : ge.terms.find? (fun t => t.pos == j) with
      | none => rw [hfj] at hjr; cases hjr
      | some tj =>
        rw [hfj] at hjr
        simp only [Bool.and_eq_true, beq_iff_eq] at hjr
        obtain ⟨_, _, _, bj, hbmj⟩ := htv.1 tj (mem_pos_of_find? hfj).1
        have hbase : addrBaseEval ρ tj.ak = addrBaseEval ρ t0.ak :=
          addrBaseEval_eq_of_sameBase ρ hjr.1
        have heval : addrEval ρ tj.ak = a0 + BitVec.ofNat 64 j := by
          dsimp only [addrEval]
          rw [hbase, hjr.2, ← BitVec.add_assoc]
          exact congrArg (· + BitVec.ofNat 64 j) ha0
        exact ⟨bj, heval ▸ hbmj.2⟩
    obtain ⟨w, hwload, hwbit⟩ := loadVal_gather_bits hbytes
    have hweq : w.setWidth n = v := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_setWidth]
      simp only [decide_eq_true hi, Bool.true_and]
      by_cases hiw : i < 8 * ge.terms.length
      · have hj : i / 8 < ge.terms.length := by omega
        have hjr := List.all_eq_true.1 hrange (i / 8) (List.mem_range.2 hj)
        cases hfj : ge.terms.find? (fun t => t.pos == i / 8) with
        | none => rw [hfj] at hjr; cases hjr
        | some tj =>
          rw [hfj] at hjr
          simp only [Bool.and_eq_true, beq_iff_eq] at hjr
          have ht' := htv.2 i hi
          rw [hfj] at ht'
          obtain ⟨bj, hbmj, hvit⟩ := ht'
          have hbase : addrBaseEval ρ tj.ak = addrBaseEval ρ t0.ak :=
            addrBaseEval_eq_of_sameBase ρ hjr.1
          have heval : addrEval ρ tj.ak = a0 + BitVec.ofNat 64 (i / 8) := by
            dsimp only [addrEval]
            rw [hbase, hjr.2, ← BitVec.add_assoc]
            exact congrArg (· + BitVec.ofNat 64 (i / 8)) ha0
          have hlb : loadVal mem (.bits 8) (a0 + BitVec.ofNat 64 (i / 8)) = some bj :=
            heval ▸ hbmj.2
          have hwb := hwbit i hiw bj hlb
          cases hbits
          exact hwb.trans hvit.symm
      · rw [bv_getLsbD_of_ge w (by omega)]
        have hlt : ∀ t ∈ ge.terms, t.pos < i / 8 := fun t htmem => by
          have ht1 := List.all_eq_true.1 hcond.2 t htmem
          have ht2 := of_decide_eq_true ht1
          omega
        have ht' := htv.2 i hi
        rw [find?_none_of_lt hlt] at ht'
        cases hbits
        exact ht'.symm
    refine ⟨w, hwload, ?_, hweq⟩
    intro heq
    subst heq
    simpa using hweq


end OptFlatLoadGather
end LeanQbe.T
