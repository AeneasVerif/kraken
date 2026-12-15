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
open PassFlatKit (listGet?_pushTypes_right ctxTypes_listGet?_rev lookupV_lt)

public theorem ctxTypes_listGet? {α : Type} {f : α → Type}
    {Γ : List α} {vs : List ((a : α) × f a)} (hΓ : CtxTypes Γ vs)
    {i : Nat} {a : α} (h : listGet? Γ i = some a) :
    ∃ v : f a, listGet? vs i = some ⟨a, v⟩ ∧ i < vs.length :=
  PassFlatKit.ctxTypes_listGet? hΓ h
public theorem checkArg_eq_true_iff {Γ : List Ty} {t : Ty} {idx : Nat} :
    checkArg Γ t (.var idx) = true ↔ listGet? Γ idx = some t :=
  PassFlatKit.checkArg_var_iff

/-! ## 0. Pure-Nat Index & Control Helpers -/

private theorem opt_none_ne_some {α : Type} {x : α} {R : Prop} (h : (none : Option α) = some x) :
    R := by cases h
private theorem ite_some_elim {α : Type} {p : Prop} [Decidable p] {a : α} {o : Option α}
    {x : α} {R : Prop} (h : (if p then some a else o) = some x)
    (ht : p → a = x → R) (hf : ¬p → o = some x → R) : R := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact ht hp (Option.some.inj h)
  · rw [ite_eq_right hp] at h; exact hf hp h
private theorem sub1_sub_lt {n i : Nat} (h : i < n) : n - 1 - i < n :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h) (Nat.succ_pos 0))
private theorem sub1_sub_invol {n i : Nat} (h : i < n) : n - 1 - (n - 1 - i) = i :=
  Nat.sub_sub_self (Nat.le_sub_one_of_lt h)
private theorem sub1_sub_add_right {n k i : Nat} (h : i < n) :
    n + k - 1 - i = (n - 1 - i) + k := by
  have h1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
  rw [Nat.sub_add_comm h1, Nat.sub_add_comm (Nat.le_sub_one_of_lt h)]
private theorem succ_sub1_sub_succ (n i : Nat) : n + 1 - 1 - (i + 1) = n - 1 - i := by
  rw [Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm 1 i]
private theorem mul8_lt_of_div {i k : Nat} (h : i < 8 * k) : i / 8 < k :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 8 k ▸ h)
private theorem lt_div8_of_mul8_le {n p i : Nat} (hp : 8 * (p + 1) ≤ n) (hi : ¬ i < n) :
    p < i / 8 := by
  have h1 : (p + 1) * 8 ≤ i := Nat.le_trans (Nat.mul_comm 8 (p + 1) ▸ hp) (Nat.le_of_not_lt hi)
  exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (Nat.succ_pos 7)).mpr h1)
private theorem testBit_255 : ∀ {r : Nat}, r < 8 → (255 : Nat).testBit r = true
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | r + 8, hr => absurd hr (Nat.not_lt_of_ge (Nat.le_add_left 8 r))

/-! ## 1. BitVec & `loadVal` Little-Endian Byte-Gather Lemmas -/

private theorem nat_div2_and {a b : Nat} (h : a &&& b = 0) : (a / 2) &&& (b / 2) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 : (a &&& b).testBit (i + 1) = false := by rw [h]; exact Nat.zero_testBit _
  rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at h1
  rw [Nat.testBit_and, Nat.zero_testBit]; exact h1
private theorem nat_or_div2 (a b : Nat) : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [← Nat.testBit_succ, Nat.testBit_or, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]
private theorem nat_or_mod2 (a b : Nat) : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
  have htb : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at htb
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hc | hc <;>
    (rw [ha, hb, hc] at htb ⊢; first | rfl | cases htb)
private theorem nat_add_eq_or_of_and_zero (a : Nat) :
    ∀ (b : Nat), a &&& b = 0 → a + b = a ||| b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hand
    cases a with
    | zero => rw [Nat.zero_add, Nat.zero_or]
    | succ a =>
      have hbit0 : ((a + 1) &&& b).testBit 0 = false := by rw [hand]; exact Nat.zero_testBit 0
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at hbit0
      have hmod_or : (a + 1) % 2 + b % 2 = ((a + 1) % 2) ||| (b % 2) := by
        rcases Nat.mod_two_eq_zero_or_one (a + 1) with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;>
          (rw [h1, h2] at hbit0 ⊢; first | rfl | cases hbit0)
      have hih := ih ((a + 1) / 2) (Nat.div_lt_self (Nat.succ_pos a) (Nat.lt_succ_self 1))
        (b / 2) (nat_div2_and hand)
      calc (a + 1) + b
          = (2 * ((a + 1) / 2) + (a + 1) % 2) + (2 * (b / 2) + b % 2) := by
              rw [Nat.div_add_mod, Nat.div_add_mod]
        _ = 2 * ((a + 1) / 2 + b / 2) + ((a + 1) % 2 + b % 2) := by
              rw [Nat.mul_add, Nat.add_assoc (2 * _), Nat.add_left_comm ((a + 1) % 2),
                ← Nat.add_assoc]
        _ = 2 * (((a + 1) ||| b) / 2) + ((a + 1) ||| b) % 2 := by
              rw [hih, ← nat_or_div2, hmod_or, ← nat_or_mod2]
        _ = (a + 1) ||| b := Nat.div_add_mod _ 2
private theorem add_eq_or_of_getLsbD_disjoint {n : Nat} (a b : BitVec n)
    (hdisj : ∀ i, i < n → !(a.getLsbD i && b.getLsbD i) = true) : a + b = a ||| b := by
  have hand : a &&& b = 0#n := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    have hd := hdisj i hi
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;>
      (rw [ha, hb] at hd; first | rfl | cases hd)
  have hnat : a.toNat &&& b.toNat = 0 := by
    have h0 := congrArg BitVec.toNat hand; rwa [BitVec.toNat_and, BitVec.toNat_zero] at h0
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_or, nat_add_eq_or_of_and_zero _ _ hnat,
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.isLt b.isLt)]
private theorem bv_ofNat_cons_shl8 {w : Nat} (n : Nat) (b : UInt8) :
    BitVec.ofNat w (n * 256 + b.toNat) = BitVec.ofNat w b.toNat ||| (BitVec.ofNat w n <<< 8) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    decide_eq_true hi, Bool.true_and, Bool.true_and]
  by_cases hi8 : i < 8
  · rw [decide_eq_true hi8, Bool.not_true, Bool.true_and, Bool.false_and, Bool.or_false,
      Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hi8)
    have h256 : 256 = (2 * q) * 2 ^ i := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, hq, Nat.pow_succ, Nat.mul_assoc,
        Nat.mul_comm (2 ^ i) (2 * q)]
    have hrew : n * 256 + b.toNat = 2 ^ i * (n * (2 * q)) + b.toNat := by
      rw [h256, ← Nat.mul_assoc, Nat.mul_comm (n * (2 * q)) (2 ^ i)]
    rw [hrew, Nat.mul_add_div (Nat.pow_pos (Nat.succ_pos 1)), Nat.add_comm (n * (2 * q)),
      Nat.mul_left_comm n 2 q, Nat.add_mul_mod_self_left]
  · have hge : 8 ≤ i := Nat.le_of_not_lt hi8
    have hlt : i - 8 < w := Nat.lt_of_le_of_lt (Nat.sub_le i 8) hi
    have hb0 : b.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (Nat.succ_pos 1) hge))
    rw [decide_eq_false hi8, Bool.not_false, Bool.true_and, Bool.true_and, BitVec.getLsbD_ofNat,
      decide_eq_true hlt, Bool.true_and, hb0, Bool.false_or,
      Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' hge]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm (n * 256) b.toNat,
      Nat.add_mul_div_right _ _ (Nat.succ_pos 255), Nat.div_eq_of_lt b.toNat_lt, Nat.zero_add]
private theorem bv_ofInt_ofBytes_cons {w : Nat} (b : UInt8) (bs : List UInt8) :
    BitVec.ofInt w (Int.ofBytes (b :: bs)) =
      BitVec.ofNat w b.toNat ||| (BitVec.ofInt w (Int.ofBytes bs) <<< 8) := by
  have hge := Int.ofBytes_ge_zero bs; have hge' := Int.ofBytes_ge_zero (b :: bs)
  have hb1 : BitVec.ofInt w (Int.ofBytes bs) = BitVec.ofNat w (Int.ofBytes bs).toNat := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg hge]
  have hb2 : BitVec.ofInt w (Int.ofBytes (b :: bs)) =
      BitVec.ofNat w (Int.ofBytes (b :: bs)).toNat := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg hge']
  have htn : (Int.ofBytes bs * 256 + (b.toNat : Int)).toNat =
      (Int.ofBytes bs).toNat * 256 + b.toNat := by
    rw [← Int.ofNat_inj, Int.toNat_of_nonneg (Int.ofBytes_cons b bs ▸ hge'),
      Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg hge]; rfl
  rw [hb1, hb2, Int.ofBytes_cons, htn]; exact bv_ofNat_cons_shl8 (Int.ofBytes bs).toNat b
private theorem getLsbD_ofBytes (bs : List UInt8) (w : Nat) :
    ∀ i, i < w → i < 8 * bs.length →
      (BitVec.ofInt w (Int.ofBytes bs)).getLsbD i =
        match bs[i / 8]? with | some b => b.toBitVec.getLsbD (i % 8) | none => false := by
  induction bs with
  | nil => intro _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | cons b bs ih =>
    intro i hiw hlt; rw [bv_ofInt_ofBytes_cons, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, decide_eq_true hiw, Bool.true_and]
    by_cases hi8 : i < 8
    · rw [decide_eq_true hi8, Bool.not_true, Bool.true_and, Bool.false_and, Bool.or_false,
        Nat.div_eq_of_lt hi8, Nat.mod_eq_of_lt hi8, List.getElem?_cons_zero]; rfl
    · have hge : 8 ≤ i := Nat.le_of_not_lt hi8
      have hb0 : b.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (Nat.succ_pos 1) hge))
      have hi8' : i = (i - 8) + 8 := (Nat.sub_add_cancel hge).symm
      have hdiv : i / 8 = (i - 8) / 8 + 1 := by
        conv => lhs; rw [hi8', Nat.add_div_right _ (Nat.succ_pos 7)]
      have hmod : i % 8 = (i - 8) % 8 := by conv => lhs; rw [hi8', Nat.add_mod_right]
      have hlt' : i - 8 < 8 * bs.length := by
        rw [List.length_cons, Nat.mul_succ, hi8'] at hlt; exact Nat.lt_of_add_lt_add_right hlt
      rw [decide_eq_false hi8, Bool.not_false, Bool.true_and, Bool.true_and, hb0, Bool.false_or,
        hdiv, hmod, List.getElem?_cons_succ]
      exact ih (i - 8) (Nat.lt_of_le_of_lt (Nat.sub_le i 8) hiw) hlt'
private theorem loadVal_bits8_iff {m : Mem 64} {a : BitVec 64} {b : BitVec 8} :
    loadVal m (.bits 8) a = some b ↔ ∃ u : UInt8, m.get? a = some u ∧ u.toBitVec = b := by
  dsimp only [loadVal]
  rw [show (Ty.bits 8).bytes = 1 from rfl, mem_loadInt_def, mem_loadBytes_def]
  have hrange : ((List.range 1).map (fun i => m.get? (a + BitVec.ofNat 64 i))).mapM id =
      (m.get? a).map (fun u => [u]) := by
    rw [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    cases m.get? a <;> rfl
  rw [hrange]
  cases hm : m.get? a with
  | none => exact ⟨(fun h => nomatch h), (fun h => by rcases h with ⟨_, hu, _⟩; exact nomatch hu)⟩
  | some u =>
    dsimp only [Option.map_some, Option.bind_some, ofBits, Int.ofBytes, List.foldr_cons,
      List.foldr_nil]
    rw [Int.zero_mul, Int.zero_add]
    have hu : BitVec.ofInt 8 (u.toNat : Int) = u.toBitVec := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, ← Int.natCast_emod, Int.toNat_natCast,
        Nat.mod_eq_of_lt u.toNat_lt]; rfl
    rw [hu, Option.some.injEq]
    exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨_, hu', hbv⟩ => Option.some.inj hu' ▸ hbv⟩
private theorem mapM_id_eq_some_of_forall {α : Type} (l : List (Option α))
    (h : ∀ x ∈ l, x.isSome) :
    ∃ vs : List α, l.mapM id = some vs ∧ vs.length = l.length ∧
      ∀ i, i < l.length → l[i]? = vs[i]?.map some := by
  induction l with
  | nil => exact ⟨[], rfl, rfl, fun _ hi => nomatch hi⟩
  | cons x xs ih =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h x List.mem_cons_self)
    obtain ⟨vs, hvs, hlen, hget⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨v :: vs, ?_, congrArg Nat.succ hlen, fun i hi => ?_⟩
    · rw [List.mapM_cons, id_eq, hv, hvs]; rfl
    · cases i with
      | zero => rw [List.getElem?_cons_zero, List.getElem?_cons_zero, hv]; rfl
      | succ i' =>
        rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact hget i' (Nat.lt_of_succ_lt_succ hi)
private theorem loadVal_gather_bits {m : Mem 64} {k : Nat} {a : BitVec 64}
    (hbytes : ∀ j, j < k → ∃ b : BitVec 8, loadVal m (.bits 8) (a + BitVec.ofNat 64 j) = some b) :
    ∃ w : BitVec (8 * k),
      loadVal m (.bits (8 * k)) a = some w ∧
      ∀ i, i < 8 * k → ∀ b : BitVec 8,
        loadVal m (.bits 8) (a + BitVec.ofNat 64 (i / 8)) = some b →
        w.getLsbD i = b.getLsbD (i % 8) := by
  let optList := (List.range k).map (fun j => m.get? (a + BitVec.ofNat 64 j))
  have hall : ∀ x ∈ optList, x.isSome := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨j, hj, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hbytes j (List.mem_range.1 hj)
    obtain ⟨u, hu, _⟩ := loadVal_bits8_iff.1 hb; exact Option.isSome_iff_exists.2 ⟨u, hu⟩
  obtain ⟨bs, hbs, hlen, hget⟩ := mapM_id_eq_some_of_forall optList hall
  have hlenk : bs.length = k := by rwa [List.length_map, List.length_range] at hlen
  have hbytesTy : (Ty.bits (8 * k)).bytes = k := by
    dsimp only [Ty.bytes, Ty.size]
    rw [Nat.mul_comm 8 k, Nat.add_comm _ 7, Nat.add_mul_div_right _ _ (Nat.succ_pos 7)]
    exact Nat.zero_add k
  refine ⟨BitVec.ofInt (8 * k) (Int.ofBytes bs), ?_, ?_⟩
  · dsimp only [loadVal]; rw [hbytesTy, mem_loadInt_def, mem_loadBytes_def, hbs]; rfl
  · intro i hi b hlb
    rw [getLsbD_ofBytes bs (8 * k) i hi (hlenk.symm ▸ hi)]
    have hdiv : i / 8 < k := mul8_lt_of_div hi
    have hoptLen : i / 8 < optList.length := by rw [List.length_map, List.length_range]; exact hdiv
    have hopt : optList[i / 8]? = some (m.get? (a + BitVec.ofNat 64 (i / 8))) := by
      dsimp only [optList]; rw [List.getElem?_map, List.getElem?_range hdiv]; rfl
    have hget' := hget (i / 8) hoptLen; rw [hopt] at hget'
    have hidx : bs[i / 8]? = some (bs[i / 8]'(hlenk.symm ▸ hdiv)) :=
      List.getElem?_eq_getElem (hlenk.symm ▸ hdiv)
    rw [hidx] at hget' ⊢
    obtain ⟨u, hu, hub⟩ := loadVal_bits8_iff.1 hlb
    rw [Option.some.inj hget'] at hu; cases hu; exact congrArg (·.getLsbD (i % 8)) hub

/-! ## 2. Context, `FKeyTy`, `EnvWf`, `EnvVal`, `EnvFEnv`, and `GatherMapOk` -/

@[expose, reducible] public def FKeyTy (Γ : List Ty) (inD : Nat) (k : FKey i64) : Prop :=
  Arg.casesOn k (fun lvl => (lvl : Nat) < inD ∧ listGet? Γ (inD - 1 - (lvl : Nat)) = some i64)
    (fun _ => True)
public theorem FKeyTy.pushTypes {Γ : List Ty} {inD : Nat} (ts : List Ty) {k : FKey i64}
    (hk : FKeyTy Γ inD k) : FKeyTy (LeanQbe.T.pushTypes ts Γ) (inD + ts.length) k := by
  cases k with
  | imm _ => trivial
  | var lvl =>
    obtain ⟨hlt, hget⟩ := hk
    refine ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _), ?_⟩
    rw [sub1_sub_add_right hlt, listGet?_pushTypes_right]; exact hget
public theorem fKeyTy_levelArg_len {Γ : List Ty} {inD : Nat} (hlen : Γ.length = inD)
    {a : Arg K i64} (hc : checkArg Γ i64 a = true) : FKeyTy Γ inD (levelArg inD a) := by
  cases a with
  | imm _ => trivial
  | var idx =>
    have hg := checkArg_eq_true_iff.mp hc
    have hlt : (idx : Nat) < inD := hlen ▸ PassFlatKit.listGet?_lt_length hg
    exact ⟨sub1_sub_lt hlt, by rw [sub1_sub_invol hlt]; exact hg⟩
private theorem checkArg_idxArg {Γ' : List Ty} {outD outLvl : Nat} {t : Ty}
    (hlt : outLvl < outD) (hg : listGet? Γ' (outD - 1 - outLvl) = some t) :
    checkArg Γ' t (idxArg outD (.var outLvl)) = true := by
  dsimp only [idxArg]; rw [ite_eq_left hlt]; exact checkArg_eq_true_iff.mpr hg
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
  refine ⟨congrArg Nat.succ hl1, congrArg Nat.succ hl2, fun u idx hg => ?_⟩
  cases idx with
  | zero =>
    cases hg
    refine ⟨outD, ?_, Nat.lt_succ_self _, ?_⟩
    · dsimp only [lookupEnv]; rw [Nat.add_sub_cancel, Nat.sub_zero, Trie.find?_insert_self]
      exact PassFlatKit.castTy_self _ _
    · rw [Nat.add_sub_cancel, Nat.sub_self]; rfl
  | succ idx' =>
    obtain ⟨outLvl, hlk, hlt, hg'⟩ := h u idx' hg
    have hltIdx : idx' < inD := hl1 ▸ PassFlatKit.listGet?_lt_length hg
    refine ⟨outLvl, ?_, Nat.lt_succ_of_lt hlt, ?_⟩
    · dsimp only [lookupEnv]
      rw [succ_sub1_sub_succ, Trie.find?_insert_ne _ _ (Nat.ne_of_lt (sub1_sub_lt hltIdx))]
      exact hlk
    · rw [sub1_sub_add_right hlt]; exact hg'
public theorem EnvWf.pushTypes {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} (he : EnvWf Γ Γ' inD outD inEnv) (ts : List Ty) :
    EnvWf (LeanQbe.T.pushTypes ts Γ) (LeanQbe.T.pushTypes ts Γ')
      (inD + ts.length) (outD + ts.length)
      (insertFreshWith (fun _ _ o => o) inD outD ts inEnv) := by
  induction ts generalizing Γ Γ' inD outD inEnv with
  | nil => exact he
  | cons t ts ih =>
    dsimp only [LeanQbe.T.pushTypes, insertFreshWith, List.length_cons]
    have h1 := ih (he.cons_fresh t)
    rwa [Nat.add_assoc inD 1 ts.length, Nat.add_comm 1 ts.length,
      Nat.add_assoc outD 1 ts.length, Nat.add_comm 1 ts.length] at h1
public theorem EnvWf.init (as : List Ty) :
    EnvWf (LeanQbe.T.pushTypes as []) (LeanQbe.T.pushTypes as []) as.length as.length
      (insertFreshWith (fun _ _ o => o) 0 0 as .empty) := by
  have he0 : EnvWf [] [] 0 0 .empty := ⟨rfl, rfl, fun _ idx h => by cases idx <;> cases h⟩
  have h1 := he0.pushTypes as; rwa [Nat.zero_add] at h1
public theorem EnvWf.cons_load_zext {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} (he : EnvWf Γ Γ' inD outD inEnv) (w n : Nat) :
    EnvWf (.bits n :: Γ) (.bits n :: .bits w :: Γ') (inD + 1) (outD + 2)
      (inEnv.insert inD ⟨.bits n, outD + 1⟩) := by
  obtain ⟨hl1, hl2, h⟩ := he
  refine ⟨congrArg Nat.succ hl1, congrArg (Nat.succ ∘ Nat.succ) hl2, fun u idx hg => ?_⟩
  cases idx with
  | zero =>
    cases hg
    refine ⟨outD + 1, ?_, Nat.lt_succ_self _, ?_⟩
    · dsimp only [lookupEnv]; rw [Nat.add_sub_cancel, Nat.sub_zero, Trie.find?_insert_self]
      exact PassFlatKit.castTy_self _ _
    · rw [show outD + 2 - 1 - (outD + 1) = 0 from by
        rw [Nat.add_sub_assoc (Nat.succ_pos 1), Nat.sub_self]]; rfl
  | succ idx' =>
    obtain ⟨outLvl, hlk, hlt, hg'⟩ := h u idx' hg
    have hltIdx : idx' < inD := hl1 ▸ PassFlatKit.listGet?_lt_length hg
    refine ⟨outLvl, ?_, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hlt), ?_⟩
    · dsimp only [lookupEnv]
      rw [succ_sub1_sub_succ, Trie.find?_insert_ne _ _ (Nat.ne_of_lt (sub1_sub_lt hltIdx))]
      exact hlk
    · rw [sub1_sub_add_right hlt]; exact hg'
public theorem checkArg_remapArg {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} (he : EnvWf Γ Γ' inD outD inEnv)
    {t : Ty} (a : Arg K t) (hc : checkArg Γ t a = true) :
    checkArg Γ' t (remapArg inD outD inEnv a) = true := by
  cases a with
  | imm _ => rfl
  | var idx =>
    obtain ⟨outLvl, hlk, hlt, hg'⟩ := he.2.2 t idx (checkArg_eq_true_iff.mp hc)
    dsimp only [remapArg]; rw [hlk]; exact checkArg_idxArg hlt hg'
public theorem checkArgs_remapArgs {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} (he : EnvWf Γ Γ' inD outD inEnv)
    {ts : List Ty} (as : Tup (Arg K) ts) (hc : checkArgs Γ as = true) :
    checkArgs Γ' (remapArgs inD outD inEnv as) = true := by
  induction ts with
  | nil => rfl
  | cons _ _ ih =>
    rcases as with ⟨a, as⟩
    dsimp only [checkArgs, remapArgs] at hc ⊢
    rw [Bool.and_eq_true] at hc ⊢
    exact ⟨checkArg_remapArg he a hc.1, ih as hc.2⟩
public theorem checkArg_remapFKey {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} (he : EnvWf Γ Γ' inD outD inEnv)
    {k : FKey i64} (hk : FKeyTy Γ inD k) :
    checkArg Γ' i64 (remapFKey outD inEnv k) = true := by
  cases k with
  | imm _ => rfl
  | var lvl =>
    obtain ⟨hlt, hg⟩ := hk
    obtain ⟨outLvl, hlk, hltOut, hg'⟩ := he.2.2 i64 (inD - 1 - lvl) hg
    dsimp only [lookupEnv] at hlk; rw [sub1_sub_invol hlt] at hlk
    cases hf : inEnv.find? lvl with
    | none => rw [hf] at hlk; cases hlk
    | some p =>
      rcases p with ⟨t', v'⟩; rw [hf] at hlk; dsimp only at hlk
      obtain ⟨heq, rfl⟩ := PassFlatKit.castTy_some_eq hlk; subst heq
      dsimp only [remapFKey]; rw [hf]; exact checkArg_idxArg hltOut hg'
@[expose] public def GatherMapWf (Γ : List Ty) (inD : Nat) (gm : Trie GatherEntry) : Prop :=
  ∀ lvl ge, gm.find? lvl = some ge →
    lvl < inD ∧ listGet? Γ (inD - 1 - lvl) = some (.bits ge.bits) ∧
    ∀ t ∈ ge.terms, 8 * (t.pos + 1) ≤ ge.bits ∧ FKeyTy Γ inD t.ptrArg
public theorem GatherMapWf.empty (Γ : List Ty) (inD : Nat) :
    GatherMapWf Γ inD .empty := fun _ _ h => opt_none_ne_some h
public theorem GatherMapWf.pushTypes {Γ : List Ty} {inD : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapWf Γ inD gm) (ts : List Ty) :
    GatherMapWf (LeanQbe.T.pushTypes ts Γ) (inD + ts.length) gm := by
  intro lvl ge hfind; obtain ⟨hlt, hget, hts⟩ := hgm lvl ge hfind
  refine ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _), ?_,
    fun t ht => ⟨(hts t ht).1, (hts t ht).2.pushTypes ts⟩⟩
  rw [sub1_sub_add_right hlt, listGet?_pushTypes_right]; exact hget
private theorem resolveGatherArg_wf {Γ : List Ty} {inD n : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapWf Γ inD gm) {a : Arg K (.bits n)} {ts : List ByteTerm}
    (hr : resolveGatherArg gm inD n a = some ts) :
    ∀ t ∈ ts, 8 * (t.pos + 1) ≤ n ∧ FKeyTy Γ inD t.ptrArg := by
  cases a with
  | imm c =>
    dsimp only [resolveGatherArg] at hr
    exact ite_some_elim hr (fun _ he _ h => nomatch (he ▸ h)) (fun _ h => opt_none_ne_some h)
  | var idx =>
    dsimp only [resolveGatherArg] at hr
    cases hf : gm.find? (inD - 1 - idx) with
    | none => rw [hf] at hr; cases hr
    | some ge =>
      rw [hf] at hr; dsimp only at hr
      refine ite_some_elim hr (fun hbits he => ?_) (fun _ h => opt_none_ne_some h)
      have hb := beq_iff_eq.1 hbits; subst he; rw [← hb]; exact (hgm _ _ hf).2.2
private def ComputeWfGoal (Γ : List Ty) (inD : Nat) (gm : Trie GatherEntry)
    {as ts : List Ty} (code : OpCode as ts) : Prop :=
  ∀ (args : Tup (Arg K) as) {ge : GatherEntry}, computeLetGather gm inD code args = some ge →
    ts = [.bits ge.bits] ∧ ∀ t ∈ ge.terms, 8 * (t.pos + 1) ≤ ge.bits ∧ FKeyTy Γ inD t.ptrArg
private theorem computeWf_none {Γ : List Ty} {inD : Nat} {gm : Trie GatherEntry}
    {as ts : List Ty} (code : OpCode as ts)
    (h : ∀ args, computeLetGather gm inD code args = none) :
    ComputeWfGoal Γ inD gm code :=
  fun args _ hc => opt_none_ne_some ((h args).symm.trans hc)
private theorem computeLetGather_wf_core {Γ : List Ty} {inD : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapWf Γ inD gm) {as ts : List Ty} (code : OpCode as ts) :
    ComputeWfGoal Γ inD gm code := by
  cases code with
  | copy t =>
    intro args ge hc; cases t with
    | bool | float _ | pair _ _ => cases hc
    | bits n =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [computeLetGather] at hc
      cases hr : resolveGatherArg gm inD n a with
      | none => rw [hr] at hc; cases hc
      | some _ => rw [hr] at hc; cases hc; exact ⟨rfl, resolveGatherArg_wf hgm hr⟩
  | add t | or t =>
    intro args ge hc; cases t with
    | bool | float _ | pair _ _ => cases hc
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [computeLetGather] at hc
      cases hra : resolveGatherArg gm inD n a with
      | none => rw [hra] at hc; cases hc
      | some tsA =>
        cases hrb : resolveGatherArg gm inD n b with
        | none => rw [hra, hrb] at hc; cases hc
        | some tsB =>
          rw [hra, hrb] at hc; dsimp only at hc
          refine ite_some_elim hc (fun _ he => ?_) (fun _ h => opt_none_ne_some h)
          subst he; exact ⟨rfl, fun t ht => (List.mem_append.1 ht).elim
            (resolveGatherArg_wf hgm hra t) (resolveGatherArg_wf hgm hrb t)⟩
  | and t =>
    intro args ge hc; cases t with
    | bool | float _ | pair _ _ => cases hc
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [computeLetGather] at hc
      cases b with
      | imm _ =>
        dsimp only at hc
        cases hr : resolveGatherArg gm inD n a with
        | none => rw [hr] at hc; cases hc
        | some _ =>
          rw [hr] at hc; dsimp only at hc
          exact ite_some_elim hc (fun _ he => he ▸ ⟨rfl, resolveGatherArg_wf hgm hr⟩)
            (fun _ h => opt_none_ne_some h)
      | var idx =>
        cases a with
        | var _ => cases hc
        | imm _ =>
          dsimp only at hc
          cases hr : resolveGatherArg gm inD n (.var idx) with
          | none => rw [hr] at hc; cases hc
          | some _ =>
            rw [hr] at hc; dsimp only at hc
            exact ite_some_elim hc (fun _ he => he ▸ ⟨rfl, resolveGatherArg_wf hgm hr⟩)
              (fun _ h => opt_none_ne_some h)
  | shl t =>
    intro args ge hc; cases t with
    | bool | float _ | pair _ _ => cases hc
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      cases b with
      | var _ => cases hc
      | imm c =>
        dsimp only [computeLetGather] at hc
        by_cases hn0 : 0 < n
        · rw [ite_eq_left hn0] at hc
          by_cases hm8 : (c.toNat % n % 8 == 0) = true
          · rw [ite_eq_left hm8] at hc
            cases hr : resolveGatherArg gm inD n a with
            | none => rw [hr] at hc; cases hc
            | some _ =>
              rw [hr] at hc; dsimp only at hc
              refine ite_some_elim hc (fun hall he => ?_) (fun _ h => opt_none_ne_some h)
              subst he; refine ⟨rfl, fun t ht => ?_⟩
              rw [List.mem_map] at ht; obtain ⟨t', ht', rfl⟩ := ht
              exact ⟨of_decide_eq_true (List.all_eq_true.1 hall t' ht'),
                (resolveGatherArg_wf hgm hr t' ht').2⟩
          · rw [ite_eq_right hm8] at hc; cases hc
        · rw [ite_eq_right hn0] at hc; cases hc
  | zext m n =>
    intro args ge hc; rcases args with ⟨a, ⟨⟩⟩; dsimp only [computeLetGather] at hc
    by_cases hmn : m ≤ n
    · rw [ite_eq_left hmn] at hc
      cases hr : resolveGatherArg gm inD m a with
      | none => rw [hr] at hc; cases hc
      | some _ =>
        rw [hr] at hc; cases hc
        exact ⟨rfl, fun t ht =>
          let h1 := resolveGatherArg_wf hgm hr t ht
          ⟨Nat.le_trans h1.1 hmn, h1.2⟩⟩
    · rw [ite_eq_right hmn] at hc; cases hc
  | trunc m n =>
    intro args ge hc; rcases args with ⟨a, ⟨⟩⟩; dsimp only [computeLetGather] at hc
    by_cases hcond : (n ≤ m && n % 8 == 0) = true
    · rw [ite_eq_left hcond] at hc
      cases hr : resolveGatherArg gm inD m a with
      | none => rw [hr] at hc; cases hc
      | some ts' =>
        rw [hr] at hc; dsimp only at hc
        by_cases hemp : (ts'.filter fun t => decide (8 * (t.pos + 1) ≤ n)).isEmpty = true
        · rw [ite_eq_left hemp] at hc; cases hc
        · rw [ite_eq_right hemp] at hc; cases hc; refine ⟨rfl, fun t ht => ?_⟩
          rw [List.mem_filter] at ht
          exact ⟨of_decide_eq_true ht.2, (resolveGatherArg_wf hgm hr t ht.1).2⟩
    · rw [ite_eq_right hcond] at hc; cases hc
  | _ => exact computeWf_none _ (fun _ => rfl)
public theorem computeLetGather_wf {Γ : List Ty} {inD : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapWf Γ inD gm) {as ts : List Ty} (code : OpCode as ts) (args : Tup (Arg K) as)
    {ge : GatherEntry} (hc : computeLetGather gm inD code args = some ge) :
    ts = [.bits ge.bits] ∧ ∀ t ∈ ge.terms, 8 * (t.pos + 1) ≤ ge.bits ∧ FKeyTy Γ inD t.ptrArg :=
  computeLetGather_wf_core hgm code args hc
public theorem matchGather_wf {Γ : List Ty} {inD : Nat} {ge : GatherEntry}
    (hge : ∀ t ∈ ge.terms, 8 * (t.pos + 1) ≤ ge.bits ∧ FKeyTy Γ inD t.ptrArg)
    {kBytes : Nat} {ptrKey : FKey i64} (hm : matchGather? ge = some (kBytes, ptrKey)) :
    8 * kBytes ≤ ge.bits ∧ FKeyTy Γ inD ptrKey := by
  dsimp only [matchGather?] at hm
  by_cases hcond : ((ge.terms.length == 2 || ge.terms.length == 4 || ge.terms.length == 8) &&
      decide (8 * ge.terms.length ≤ ge.bits) &&
      ge.terms.all fun t => decide (t.pos < ge.terms.length)) = true
  · rw [ite_eq_left hcond] at hm
    have hc1 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcond).1
    cases hf : ge.terms.find? (fun t => t.pos == 0) with
    | none => rw [hf] at hm; cases hm
    | some t0 =>
      rw [hf] at hm; dsimp only at hm
      refine ite_some_elim hm (fun _ he => ?_) (fun _ h => opt_none_ne_some h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨of_decide_eq_true hc1.2, (hge t0 (List.mem_of_find?_eq_some hf)).2⟩
  · rw [ite_eq_right hcond] at hm; cases hm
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
  refine ⟨h1 ▸ PassFlatKit.ctxTypes_len_eq hΓ, h2 ▸ PassFlatKit.ctxTypes_len_eq hΓ', ?_⟩
  intro t idx hg
  obtain ⟨v, hget, _⟩ := ctxTypes_listGet? hΓ hg
  have hlk : lookupV inVs t idx = some v := by
    dsimp only [lookupV]; rw [hget]; exact PassFlatKit.castTy_self _ _
  obtain ⟨outLvl, hle, hlt, hlk'⟩ := hv t idx v hlk
  refine ⟨outLvl, hle, hlt, ?_⟩
  dsimp only [lookupV] at hlk'
  cases hg' : listGet? outVs (outD - 1 - outLvl) with
  | none => rw [hg'] at hlk'; cases hlk'
  | some p =>
    rcases p with ⟨t', v'⟩; rw [hg'] at hlk'
    obtain ⟨ht', _⟩ := PassFlatKit.castTy_some_eq hlk'; subst ht'
    exact ctxTypes_listGet?_rev hΓ' hg'
public theorem EnvVal.cons_fresh {Γ Γ' : List Ty} {inD outD : Nat} {inEnv : Trie ((t : Ty) × K t)}
    {inVs outVs : List ((t : Ty) × Val t)} (he : EnvVal Γ Γ' inD outD inEnv inVs outVs)
    (t : Ty) (v : Val t) :
    EnvVal (t :: Γ) (t :: Γ') (inD + 1) (outD + 1) (inEnv.insert inD ⟨t, outD⟩)
      (⟨t, v⟩ :: inVs) (⟨t, v⟩ :: outVs) := by
  obtain ⟨hΓ, hΓ', h1, h2, hv⟩ := he
  refine ⟨.cons hΓ, .cons hΓ', congrArg Nat.succ h1, congrArg Nat.succ h2, fun u idx vu hlk => ?_⟩
  cases idx with
  | zero =>
    dsimp only [lookupV, listGet?] at hlk
    obtain ⟨rfl, rfl⟩ := PassFlatKit.castTy_some_eq hlk
    refine ⟨outD, ?_, Nat.lt_succ_self _, ?_⟩
    · dsimp only [lookupEnv]; rw [Nat.add_sub_cancel, Nat.sub_zero, Trie.find?_insert_self]
      exact PassFlatKit.castTy_self _ _
    · rw [Nat.add_sub_cancel, Nat.sub_self]; dsimp only [lookupV, listGet?]
      exact PassFlatKit.castTy_self _ _
  | succ idx' =>
    obtain ⟨outLvl, hle, hlt, hlkOut⟩ := hv u idx' vu hlk
    have hltIdx : idx' < inD := h1 ▸ lookupV_lt hlk
    refine ⟨outLvl, ?_, Nat.lt_succ_of_lt hlt, ?_⟩
    · dsimp only [lookupEnv]
      rw [succ_sub1_sub_succ, Trie.find?_insert_ne _ _ (Nat.ne_of_lt (sub1_sub_lt hltIdx))]
      exact hle
    · rw [sub1_sub_add_right hlt]; exact hlkOut
public theorem EnvVal.pushTup {Γ Γ' : List Ty} {inD outD : Nat} {inEnv : Trie ((t : Ty) × K t)}
    {inVs outVs : List ((t : Ty) × Val t)} (he : EnvVal Γ Γ' inD outD inEnv inVs outVs)
    {ts : List Ty} (xs : Tup Val ts) :
    EnvVal (LeanQbe.T.pushTypes ts Γ) (LeanQbe.T.pushTypes ts Γ')
      (inD + ts.length) (outD + ts.length)
      (insertFreshWith (fun _ _ o => o) inD outD ts inEnv)
      (LeanQbe.T.pushTup xs inVs) (LeanQbe.T.pushTup xs outVs) := by
  induction ts generalizing Γ Γ' inD outD inEnv inVs outVs with
  | nil => cases xs; exact he
  | cons t ts ih =>
    rcases xs with ⟨x, xs⟩
    dsimp only [LeanQbe.T.pushTypes, LeanQbe.T.pushTup, insertFreshWith, List.length_cons]
    have h1 := ih (he.cons_fresh t x) xs
    rwa [Nat.add_assoc inD 1 ts.length, Nat.add_comm 1 ts.length,
      Nat.add_assoc outD 1 ts.length, Nat.add_comm 1 ts.length] at h1
public theorem EnvVal.cons_load_zext {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} {inVs outVs : List ((t : Ty) × Val t)}
    (he : EnvVal Γ Γ' inD outD inEnv inVs outVs) (w n : Nat) (vw : BitVec w) (vn : BitVec n) :
    EnvVal (.bits n :: Γ) (.bits n :: .bits w :: Γ') (inD + 1) (outD + 2)
      (inEnv.insert inD ⟨.bits n, outD + 1⟩) (⟨.bits n, vn⟩ :: inVs)
      (⟨.bits n, vn⟩ :: ⟨.bits w, vw⟩ :: outVs) := by
  obtain ⟨hΓ, hΓ', h1, h2, hv⟩ := he
  refine ⟨.cons hΓ, .cons (.cons hΓ'), congrArg Nat.succ h1,
    congrArg (Nat.succ ∘ Nat.succ) h2, fun u idx vu hlk => ?_⟩
  cases idx with
  | zero =>
    dsimp only [lookupV, listGet?] at hlk
    obtain ⟨rfl, rfl⟩ := PassFlatKit.castTy_some_eq hlk
    refine ⟨outD + 1, ?_, Nat.lt_succ_self _, ?_⟩
    · dsimp only [lookupEnv]; rw [Nat.add_sub_cancel, Nat.sub_zero, Trie.find?_insert_self]
      exact PassFlatKit.castTy_self _ _
    · rw [show outD + 2 - 1 - (outD + 1) = 0 from by
        rw [Nat.add_sub_assoc (Nat.succ_pos 1), Nat.sub_self]]
      dsimp only [lookupV, listGet?]; exact PassFlatKit.castTy_self _ _
  | succ idx' =>
    obtain ⟨outLvl, hle, hlt, hlkOut⟩ := hv u idx' vu hlk
    have hltIdx : idx' < inD := h1 ▸ lookupV_lt hlk
    refine ⟨outLvl, ?_, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hlt), ?_⟩
    · dsimp only [lookupEnv]
      rw [succ_sub1_sub_succ, Trie.find?_insert_ne _ _ (Nat.ne_of_lt (sub1_sub_lt hltIdx))]
      exact hle
    · rw [sub1_sub_add_right hlt]; exact hlkOut
private theorem denoteArg_idxArg {outVs : List ((t : Ty) × Val t)} {outD outLvl : Nat}
    {t : Ty} {v : Val t} (hlt : outLvl < outD)
    (hlk : lookupV outVs t (outD - 1 - outLvl) = some v) :
    denoteArg outVs (idxArg outD (.var outLvl)) = some (.var v) := by
  dsimp only [denoteArg, idxArg]; rw [ite_eq_left hlt, hlk]
public theorem denoteArg_remapArg {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} {inVs outVs : List ((t : Ty) × Val t)}
    (he : EnvVal Γ Γ' inD outD inEnv inVs outVs) {t : Ty} (a : Arg K t)
    (hc : checkArg Γ t a = true) :
    ∃ av, denoteArg inVs a = some av ∧ denoteArg outVs (remapArg inD outD inEnv a) = some av := by
  cases a with
  | imm c => exact ⟨.imm c, rfl, rfl⟩
  | var idx =>
    obtain ⟨v, hget, _⟩ := ctxTypes_listGet? he.1 (checkArg_eq_true_iff.mp hc)
    have hlk : lookupV inVs t idx = some v := by
      dsimp only [lookupV]; rw [hget]; exact PassFlatKit.castTy_self _ _
    obtain ⟨outLvl, hle, hlt, hlkOut⟩ := he.2.2.2.2 t idx v hlk
    refine ⟨.var v, by dsimp only [denoteArg]; rw [hlk], ?_⟩
    dsimp only [remapArg]; rw [hle]; exact denoteArg_idxArg hlt hlkOut
public theorem denoteArgs_remapArgs {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} {inVs outVs : List ((t : Ty) × Val t)}
    (he : EnvVal Γ Γ' inD outD inEnv inVs outVs)
    {ts : List Ty} (as : Tup (Arg K) ts) (hc : checkArgs Γ as = true) :
    ∃ avs, denoteArgs inVs as = some avs ∧
      denoteArgs outVs (remapArgs inD outD inEnv as) = some avs := by
  induction ts with
  | nil => cases as; exact ⟨(), rfl, rfl⟩
  | cons _ _ ih =>
    rcases as with ⟨a, as⟩; dsimp only [checkArgs] at hc; rw [Bool.and_eq_true] at hc
    obtain ⟨av, ha1, ha2⟩ := denoteArg_remapArg he a hc.1
    obtain ⟨avs, has1, has2⟩ := ih as hc.2
    refine ⟨(av, avs), ?_, ?_⟩
    · dsimp only [denoteArgs]; rw [ha1, has1]
    · dsimp only [remapArgs, denoteArgs]; rw [ha2, has2]
@[expose] public def EnvFEnv (ρ : FEnv) (inD : Nat) (inVs : List ((t : Ty) × Val t)) : Prop :=
  inVs.length = inD ∧
  ∀ (t : Ty) (idx : Nat) (v : Val t), lookupV inVs t idx = some v →
    idx < inD ∧ ρ t (inD - 1 - idx) = v
public theorem EnvFEnv.cons {ρ : FEnv} {inD : Nat} {inVs : List ((t : Ty) × Val t)}
    (h : EnvFEnv ρ inD inVs) (t : Ty) (v : Val t) :
    EnvFEnv (fupd ρ inD v) (inD + 1) (⟨t, v⟩ :: inVs) := by
  obtain ⟨hlen, hv⟩ := h
  refine ⟨congrArg Nat.succ hlen, fun u idx vu hlk => ?_⟩
  cases idx with
  | zero =>
    dsimp only [lookupV, listGet?] at hlk
    obtain ⟨rfl, rfl⟩ := PassFlatKit.castTy_some_eq hlk
    exact ⟨Nat.succ_pos inD, by rw [Nat.add_sub_cancel, Nat.sub_zero, fupd_eq]⟩
  | succ idx' =>
    obtain ⟨hlt, hρ⟩ := hv u idx' vu hlk
    exact ⟨Nat.succ_lt_succ hlt, by
      rw [succ_sub1_sub_succ, fupd_ne ρ v (Nat.ne_of_lt (sub1_sub_lt hlt))]; exact hρ⟩
public theorem EnvFEnv.pushTup {ρ : FEnv} {inD : Nat} {inVs : List ((t : Ty) × Val t)}
    (h : EnvFEnv ρ inD inVs) {ts : List Ty} (xs : Tup Val ts) :
    EnvFEnv (fupdTup ρ inD xs) (inD + ts.length) (LeanQbe.T.pushTup xs inVs) := by
  induction ts generalizing ρ inD inVs with
  | nil => cases xs; exact h
  | cons t ts ih =>
    rcases xs with ⟨x, xs⟩
    dsimp only [fupdTup, LeanQbe.T.pushTup, List.length_cons]
    have h1 := ih (h.cons t x) xs
    rwa [Nat.add_assoc inD 1 ts.length, Nat.add_comm 1 ts.length] at h1
public theorem denoteArg_remapFKey {Γ Γ' : List Ty} {inD outD : Nat}
    {inEnv : Trie ((t : Ty) × K t)} {inVs outVs : List ((t : Ty) × Val t)} {ρ : FEnv}
    (he : EnvVal Γ Γ' inD outD inEnv inVs outVs) (hρ : EnvFEnv ρ inD inVs)
    {k : FKey i64} (hk : FKeyTy Γ inD k) :
    ∃ av, denoteArg outVs (remapFKey outD inEnv k) = some av ∧ av.val = FKey.fev ρ k := by
  cases k with
  | imm c => exact ⟨.imm c, rfl, rfl⟩
  | var lvl =>
    obtain ⟨hlt, hg⟩ := hk
    obtain ⟨v, hget, _⟩ := ctxTypes_listGet? he.1 hg
    have hlk : lookupV inVs i64 (inD - 1 - lvl) = some v := by
      dsimp only [lookupV]; rw [hget]; exact PassFlatKit.castTy_self _ _
    have hρv : ρ i64 lvl = v := by
      have h1 := (hρ.2 i64 (inD - 1 - lvl) v hlk).2; rwa [sub1_sub_invol hlt] at h1
    obtain ⟨outLvl, hle, hltOut, hlkOut⟩ := he.2.2.2.2 i64 (inD - 1 - lvl) v hlk
    dsimp only [lookupEnv] at hle; rw [sub1_sub_invol hlt] at hle
    cases hf : inEnv.find? lvl with
    | none => rw [hf] at hle; cases hle
    | some p =>
      rcases p with ⟨t', v'⟩; rw [hf] at hle; dsimp only at hle
      obtain ⟨rfl, rfl⟩ := PassFlatKit.castTy_some_eq hle
      refine ⟨.var v, ?_, hρv.symm⟩
      dsimp only [remapFKey]; rw [hf]; exact denoteArg_idxArg hltOut hlkOut
@[expose] public def TupFLt (b : Nat) : {ts : List Ty} → Tup FKey ts → Prop
  | [] => fun _ => True
  | _ :: _ => fun p => FKey.FLt b p.1 ∧ TupFLt b p.2
@[expose] public def tupFev (ρ : FEnv) : {ts : List Ty} → Tup FKey ts → Tup Val ts
  | [] => fun _ => ()
  | _ :: _ => fun p => (FKey.fev ρ p.1, tupFev ρ p.2)
public theorem levelArg_fev {Γ : List Ty} {inD : Nat} {inVs : List ((t : Ty) × Val t)}
    {ρ : FEnv} (hΓ : CtxTypes Γ inVs) (hρ : EnvFEnv ρ inD inVs)
    {t : Ty} {a : Arg K t} {av : Arg Val t}
    (hc : checkArg Γ t a = true) (hd : denoteArg inVs a = some av) :
    FKey.FLt inD (levelArg inD a) ∧ FKey.fev ρ (levelArg inD a) = av.val := by
  cases a with
  | imm _ => cases hd; exact ⟨trivial, rfl⟩
  | var idx =>
    obtain ⟨v, hget, _⟩ := ctxTypes_listGet? hΓ (checkArg_eq_true_iff.mp hc)
    have hlk : lookupV inVs t idx = some v := by
      dsimp only [lookupV]; rw [hget]; exact PassFlatKit.castTy_self _ _
    dsimp only [denoteArg] at hd; rw [hlk] at hd; cases hd
    obtain ⟨hlt, hρv⟩ := hρ.2 t idx v hlk
    exact ⟨sub1_sub_lt hlt, hρv⟩
public theorem levelArgs_fev {Γ : List Ty} {inD : Nat} {inVs : List ((t : Ty) × Val t)}
    {ρ : FEnv} (hΓ : CtxTypes Γ inVs) (hρ : EnvFEnv ρ inD inVs)
    {ts : List Ty} {as : Tup (Arg K) ts} {avs : Tup (Arg Val) ts}
    (hc : checkArgs Γ as = true) (hd : denoteArgs inVs as = some avs) :
    TupFLt inD (levelArgs inD as) ∧ tupFev ρ (levelArgs inD as) = vals avs := by
  induction ts with
  | nil => cases as; cases avs; exact ⟨trivial, rfl⟩
  | cons _ _ ih =>
    rcases as with ⟨a, as⟩; dsimp only [checkArgs] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [denoteArgs] at hd
    cases hda : denoteArg inVs a with
    | none => rw [hda] at hd; cases hd
    | some av =>
      cases hdas : denoteArgs inVs as with
      | none => rw [hda, hdas] at hd; cases hd
      | some avs' =>
        rw [hda, hdas] at hd; cases hd
        obtain ⟨h1a, h2a⟩ := levelArg_fev hΓ hρ hc.1 hda
        obtain ⟨h1as, h2as⟩ := ih hc.2 hdas
        exact ⟨⟨h1a, h1as⟩, Prod.ext h2a h2as⟩

/-! ## 2b. Symbolic Address Map (`BaseOffOk`, `stepBaseOff_good`) -/

private theorem fkey64Beq_iff_eq {a b : FKey i64} : fkey64Beq a b = true ↔ a = b := by
  cases a <;> cases b
  · exact beq_iff_eq.trans ⟨congrArg Arg.var, Arg.var.inj⟩
  · exact ⟨Bool.noConfusion, fun h => nomatch h⟩
  · exact ⟨Bool.noConfusion, fun h => nomatch h⟩
  · exact beq_iff_eq.trans ⟨congrArg Arg.imm, Arg.imm.inj⟩
private theorem fkey32Beq_iff_eq {a b : FKey (.bits 32)} : fkey32Beq a b = true ↔ a = b := by
  cases a <;> cases b
  · exact beq_iff_eq.trans ⟨congrArg Arg.var, Arg.var.inj⟩
  · exact ⟨Bool.noConfusion, fun h => nomatch h⟩
  · exact ⟨Bool.noConfusion, fun h => nomatch h⟩
  · exact beq_iff_eq.trans ⟨congrArg Arg.imm, Arg.imm.inj⟩
private theorem idxKeyBeq_iff_eq {a b : IdxKey} : idxKeyBeq a b = true ↔ a = b := by
  cases a <;> cases b <;> first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact fkey64Beq_iff_eq.trans ⟨congrArg IdxKey.k64, IdxKey.k64.inj⟩
    | exact fkey32Beq_iff_eq.trans ⟨congrArg IdxKey.zext32, IdxKey.zext32.inj⟩
    | exact fkey32Beq_iff_eq.trans ⟨congrArg IdxKey.sext32, IdxKey.sext32.inj⟩
    | exact ⟨Bool.noConfusion, IdxKey.noConfusion⟩
private theorem sameBase_iff {a b : MemAddrKey} :
    a.sameBase b = true ↔ a.base = b.base ∧ a.idx = b.idx ∧ a.scale = b.scale := by
  simp only [MemAddrKey.sameBase, Bool.and_eq_true, fkey64Beq_iff_eq, idxKeyBeq_iff_eq,
    beq_iff_eq, and_assoc]
@[expose] public def idxKeyEval (ρ : FEnv) (ik : IdxKey) : BitVec 64 :=
  IdxKey.casesOn ik 0#64 (fun k => FKey.fev ρ k) (fun k => (FKey.fev ρ k).setWidth 64)
    (fun k => (FKey.fev ρ k).signExtend 64)
@[expose] public def idxKeyFLt (next : Nat) (ik : IdxKey) : Prop :=
  IdxKey.casesOn ik True (fun k => FKey.FLt next k) (fun k => FKey.FLt next k)
    (fun k => FKey.FLt next k)
private theorem idxKeyFLt.le {b₁ b₂ : Nat} (h : b₁ ≤ b₂) {ik : IdxKey} (hk : idxKeyFLt b₁ ik) :
    idxKeyFLt b₂ ik := by
  cases ik with | none => trivial | k64 _ | zext32 _ | sext32 _ => exact FKey.FLt.le h hk
private theorem idxKeyFLt.mono {b : Nat} {ik : IdxKey} (h : idxKeyFLt b ik) :
    idxKeyFLt (b + 1) ik := idxKeyFLt.le (Nat.le_succ b) h
private theorem idxKeyEval_congr {ρ₁ ρ₂ : FEnv} {b : Nat}
    (h : ∀ {u} {k : FKey u}, FKey.FLt b k → FKey.fev ρ₁ k = FKey.fev ρ₂ k)
    {ik : IdxKey} (hk : idxKeyFLt b ik) : idxKeyEval ρ₁ ik = idxKeyEval ρ₂ ik := by
  cases ik with
  | none => rfl | k64 _ => exact h hk
  | zext32 _ => exact congrArg (BitVec.setWidth 64) (h hk)
  | sext32 _ => exact congrArg (BitVec.signExtend 64) (h hk)
private theorem idxKeyEval_fupd {ρ : FEnv} {b : Nat} {u : Ty} (v : Val u) {ik : IdxKey}
    (h : idxKeyFLt b ik) : idxKeyEval (fupd ρ b v) ik = idxKeyEval ρ ik :=
  idxKeyEval_congr (fun hk => FKey.fev_fupd v hk) h
private theorem idxKeyEval_fupdTup {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts)
    {ik : IdxKey} (h : idxKeyFLt b ik) : idxKeyEval (fupdTup ρ b xs) ik = idxKeyEval ρ ik :=
  idxKeyEval_congr (fun hk => FKey.fev_fupdTup xs hk) h
@[expose] public def addrBaseEval (ρ : FEnv) (ak : MemAddrKey) : BitVec 64 :=
  FKey.fev ρ ak.base + idxKeyEval ρ ak.idx * ak.scale
@[expose] public def addrEval (ρ : FEnv) (ak : MemAddrKey) : BitVec 64 :=
  addrBaseEval ρ ak + ak.off
@[expose] public def addrFLt (next : Nat) (ak : MemAddrKey) : Prop :=
  FKey.FLt next ak.base ∧ idxKeyFLt next ak.idx
private theorem addrFLt.le {b₁ b₂ : Nat} (h : b₁ ≤ b₂) {ak : MemAddrKey} (hk : addrFLt b₁ ak) :
    addrFLt b₂ ak := ⟨hk.1.le h, idxKeyFLt.le h hk.2⟩
public theorem addrFLt.mono {b : Nat} {ak : MemAddrKey} (h : addrFLt b ak) :
    addrFLt (b + 1) ak := addrFLt.le (Nat.le_succ b) h
private theorem addrEval_fupd {ρ : FEnv} {b : Nat} {u : Ty} (v : Val u) {ak : MemAddrKey}
    (h : addrFLt b ak) : addrEval (fupd ρ b v) ak = addrEval ρ ak := by
  simp only [addrEval, addrBaseEval, FKey.fev_fupd v h.1, idxKeyEval_fupd v h.2]
private theorem addrEval_fupdTup {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts)
    {ak : MemAddrKey} (h : addrFLt b ak) : addrEval (fupdTup ρ b xs) ak = addrEval ρ ak := by
  simp only [addrEval, addrBaseEval, FKey.fev_fupdTup xs h.1, idxKeyEval_fupdTup xs h.2]
private theorem addrBaseEval_eq_of_sameBase (ρ : FEnv) {a b : MemAddrKey}
    (h : a.sameBase b = true) : addrBaseEval ρ a = addrBaseEval ρ b := by
  obtain ⟨h1, h2, h3⟩ := sameBase_iff.1 h; simp only [addrBaseEval, h1, h2, h3]
private theorem addrEval_var_eq (ρ : FEnv) (i : Nat) : addrEval ρ (.var i) = ρ i64 i := by
  dsimp only [addrEval, addrBaseEval, MemAddrKey.var, idxKeyEval, FKey.fev]
  rw [BitVec.zero_mul, BitVec.add_zero, BitVec.add_zero]
private theorem addrEval_const_eq (ρ : FEnv) (c : BitVec 64) : addrEval ρ (.const c) = c := by
  dsimp only [addrEval, addrBaseEval, MemAddrKey.const, idxKeyEval, FKey.fev]
  rw [BitVec.zero_mul, BitVec.add_zero, BitVec.zero_add]
@[expose] public def BaseOffOk (ρ : FEnv) (next : Nat) (m : BaseOffMap) : Prop :=
  (∀ i < next,
    let e := m.getD i ⟨.var i, .k64 (.var i)⟩
    addrFLt next e.ak ∧ addrEval ρ e.ak = ρ i64 i ∧
    idxKeyFLt next e.idxSelf ∧ idxKeyEval ρ e.idxSelf = ρ i64 i) ∧
  (∀ i ≥ next, m.find? i = none)
public theorem BaseOffOk.empty (ρ : FEnv) (next : Nat) : BaseOffOk ρ next .empty :=
  ⟨fun i hi => by simp only [Trie.getD_empty]; exact ⟨⟨hi, trivial⟩, addrEval_var_eq ρ i, hi, rfl⟩,
   fun _ _ => rfl⟩
private theorem BaseOffOk.entry_fupd {ρ : FEnv} {next i : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) {u : Ty} (v : Val u) (hlt : i < next) :
    let e := m.getD i ⟨.var i, .k64 (.var i)⟩
    addrFLt (next + 1) e.ak ∧ addrEval (fupd ρ next v) e.ak = fupd ρ next v i64 i ∧
    idxKeyFLt (next + 1) e.idxSelf ∧
    idxKeyEval (fupd ρ next v) e.idxSelf = fupd ρ next v i64 i := by
  obtain ⟨hflt, hev, hiflt, hiev⟩ := hm.1 i hlt
  exact ⟨addrFLt.mono hflt, by rw [addrEval_fupd v hflt, fupd_ne ρ v (Nat.ne_of_lt hlt)]; exact hev,
    idxKeyFLt.mono hiflt,
    by rw [idxKeyEval_fupd v hiflt, fupd_ne ρ v (Nat.ne_of_lt hlt)]; exact hiev⟩
public theorem BaseOffOk.upd_fupd {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) {u : Ty} (v : Val u) :
    BaseOffOk (fupd ρ next v) (next + 1) m := by
  refine ⟨fun i hi => ?_, fun i hi => hm.2 i (Nat.le_of_succ_le hi)⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hlt | rfl
  · exact hm.entry_fupd v hlt
  · simp only [Trie.getD, hm.2 i (Nat.le_refl i), Option.getD_none]
    exact ⟨⟨hi, trivial⟩, addrEval_var_eq _ i, hi, rfl⟩
public theorem BaseOffOk.upd_fupdTup {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) {ts : List Ty} (xs : Tup Val ts) :
    BaseOffOk (fupdTup ρ next xs) (next + ts.length) m := by
  induction ts generalizing ρ next with
  | nil => cases xs; exact hm
  | cons _ ts ih =>
    rcases xs with ⟨x, xs⟩; have h1 := ih (hm.upd_fupd x) xs
    dsimp only [fupdTup, List.length_cons]; rwa [Nat.add_assoc, Nat.add_comm 1 ts.length] at h1
private theorem BaseOffOk.insert_next {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) (v : Val i64) {e : BaseOffEntry}
    (hakFlt : addrFLt (next + 1) e.ak) (hakEv : addrEval (fupd ρ next v) e.ak = v)
    (hiFlt : idxKeyFLt (next + 1) e.idxSelf) (hiEv : idxKeyEval (fupd ρ next v) e.idxSelf = v) :
    BaseOffOk (fupd ρ next v) (next + 1) (m.insert next e) :=
  ⟨fun i hi => by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hlt | rfl
    · rw [Trie.getD_insert_ne m e ⟨.var i, .k64 (.var i)⟩ (Nat.ne_of_lt hlt)]
      exact hm.entry_fupd v hlt
    · simp only [Trie.getD_insert_self]
      exact ⟨hakFlt, by rw [fupd_eq]; exact hakEv, hiFlt, by rw [fupd_eq]; exact hiEv⟩,
   fun i hi => by
     rw [Trie.find?_insert_ne m e (Nat.ne_of_gt hi)]; exact hm.2 i (Nat.le_of_succ_le hi)⟩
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
    refine ⟨⟨trivial, trivial⟩, addrEval_const_eq ρ c, ?_, ?_⟩
    · by_cases h0 : (c == 0#64) = true
      · rw [ite_eq_left h0]; trivial
      · rw [ite_eq_right h0]; trivial
    · by_cases h0 : (c == 0#64) = true
      · rw [ite_eq_left h0, beq_iff_eq.1 h0]; rfl
      · rw [ite_eq_right h0]; rfl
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
private theorem ak_eval_of_const {ρ : FEnv} {ak : MemAddrKey} {v : BitVec 64}
    (ev : addrEval ρ ak = v) (hb : ak.base = .imm 0#64) (hs : ak.scale = 0#64) : ak.off = v := by
  dsimp only [addrEval, addrBaseEval] at ev
  rw [hb, hs, show FKey.fev ρ (.imm 0#64 : FKey i64) = 0#64 from rfl,
    BitVec.mul_zero, BitVec.add_zero, BitVec.zero_add] at ev; exact ev
private theorem ak_eval_of_scale0 {ρ : FEnv} {ak : MemAddrKey} {v : BitVec 64}
    (ev : addrEval ρ ak = v) (hs : ak.scale = 0#64) : FKey.fev ρ ak.base + ak.off = v := by
  dsimp only [addrEval, addrBaseEval] at ev
  rw [hs, BitVec.mul_zero, BitVec.add_zero] at ev; exact ev
private theorem ak_eval_of_base0 {ρ : FEnv} {ak : MemAddrKey} {v : BitVec 64}
    (ev : addrEval ρ ak = v) (hb : ak.base = .imm 0#64) :
    idxKeyEval ρ ak.idx * ak.scale + ak.off = v := by
  dsimp only [addrEval, addrBaseEval] at ev
  rw [hb, show FKey.fev ρ (.imm 0#64 : FKey i64) = 0#64 from rfl, BitVec.zero_add] at ev; exact ev
private theorem addAddr_off_l {ρ : FEnv} {next : Nat} {ka kb : MemAddrKey} {vx vy : Val i64}
    (hkB : addrFLt next kb) (evA : addrEval ρ ka = vx) (evB : addrEval ρ kb = vy)
    (hc : (fkey64Beq ka.base (.imm 0#64) && ka.scale == 0#64) = true) :
    addrFLt next { kb with off := kb.off + ka.off } ∧
      addrEval ρ { kb with off := kb.off + ka.off } = vx + vy := by
  have hcp := (Bool.and_eq_true _ _).mp hc
  have ha := ak_eval_of_const evA (fkey64Beq_iff_eq.1 hcp.1) (beq_iff_eq.1 hcp.2)
  refine ⟨hkB, ?_⟩; dsimp only [addrEval, addrBaseEval] at evB ⊢
  rw [← BitVec.add_assoc, evB, ha, BitVec.add_comm]
private theorem addAddr_bs_l {ρ : FEnv} {next : Nat} {ka kb : MemAddrKey} {vx vy : Val i64}
    (hkA : addrFLt next ka) (hkB : addrFLt next kb) (evA : addrEval ρ ka = vx)
    (evB : addrEval ρ kb = vy) (hc : (ka.scale == 0#64 && fkey64Beq kb.base (.imm 0#64)) = true) :
    addrFLt next { base := ka.base, idx := kb.idx, scale := kb.scale, off := ka.off + kb.off } ∧
      addrEval ρ { base := ka.base, idx := kb.idx, scale := kb.scale, off := ka.off + kb.off } =
        vx + vy := by
  have hcp := (Bool.and_eq_true _ _).mp hc
  refine ⟨⟨hkA.1, hkB.2⟩, ?_⟩; dsimp only [addrEval, addrBaseEval]
  rw [bv_add4, ak_eval_of_scale0 evA (beq_iff_eq.1 hcp.1),
    ak_eval_of_base0 evB (fkey64Beq_iff_eq.1 hcp.2)]
private theorem addAddr_var2 {ρ : FEnv} {next : Nat} {v₁ v₂ : Nat} {k₂ : IdxKey}
    {o₁ o₂ : BitVec 64} {x y : Val i64} (hv : FKey.FLt next (.var v₁ : FKey i64))
    (hkf : idxKeyFLt next k₂) (hke : idxKeyEval ρ k₂ = FKey.fev ρ (.var v₂ : FKey i64))
    (hx : FKey.fev ρ (.var v₁ : FKey i64) + o₁ = x)
    (hy : FKey.fev ρ (.var v₂ : FKey i64) + o₂ = y) :
    addrFLt next { base := .var v₁, idx := k₂, scale := 1#64, off := o₁ + o₂ } ∧
      addrEval ρ { base := .var v₁, idx := k₂, scale := 1#64, off := o₁ + o₂ } = x + y :=
  ⟨⟨hv, hkf⟩, by dsimp only [addrEval, addrBaseEval]; rw [hke, BitVec.mul_one, bv_add4, hx, hy]⟩
private theorem addAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffOk ρ next m)
    {x y : FKey i64} (hx : FKey.FLt next x) (hy : FKey.FLt next y) {ak : MemAddrKey}
    (h : addAddr m x y = some ak) :
    addrFLt next ak ∧ addrEval ρ ak = FKey.fev ρ x + FKey.fev ρ y := by
  obtain ⟨h1Flt, h1Ev⟩ := resolveKey_good hm hx; obtain ⟨h2Flt, h2Ev⟩ := resolveKey_good hm hy
  dsimp only [addAddr] at h
  refine ite_some_elim h (fun c1 he => he ▸ addAddr_off_l h2Flt h1Ev h2Ev c1) fun _ h => ?_
  refine ite_some_elim h (fun c2 he => by
    subst he; have r := addAddr_off_l h1Flt h2Ev h1Ev c2
    exact ⟨r.1, r.2.trans (BitVec.add_comm _ _)⟩)
    fun _ h => ?_
  refine ite_some_elim h (fun c3 he => he ▸ addAddr_bs_l h1Flt h2Flt h1Ev h2Ev c3) fun _ h => ?_
  refine ite_some_elim h (fun c4 he => by
    subst he; have r := addAddr_bs_l h2Flt h1Flt h2Ev h1Ev c4; refine ⟨r.1, ?_⟩
    dsimp only [addrEval, addrBaseEval] at r ⊢
    rw [BitVec.add_comm (resolveKey m x).off, r.2, BitVec.add_comm]) fun _ h => ?_
  by_cases c5 : ((resolveKey m x).scale == 0#64 && (resolveKey m y).scale == 0#64) = true
  · rw [ite_eq_left c5] at h; have c5p := (Bool.and_eq_true _ _).mp c5
    have ha1 := ak_eval_of_scale0 h1Ev (beq_iff_eq.1 c5p.1)
    have ha2 := ak_eval_of_scale0 h2Ev (beq_iff_eq.1 c5p.2)
    cases hb1 : (resolveKey m x).base <;> cases hb2 : (resolveKey m y).base <;>
      rw [hb1, hb2] at h <;> try cases h
    next v₁ v₂ =>
      have hv1 : FKey.FLt next (.var v₁) := hb1 ▸ h1Flt.1
      have hv2 : FKey.FLt next (.var v₂) := hb2 ▸ h2Flt.1
      obtain ⟨hi1Flt, hi1Ev⟩ := resolveIdx_good hm hv1
      obtain ⟨hi2Flt, hi2Ev⟩ := resolveIdx_good hm hv2
      refine ite_some_elim h
        (fun _ he => he ▸ addAddr_var2 hv1 hi2Flt hi2Ev (hb1 ▸ ha1) (hb2 ▸ ha2))
        fun hlt1 h => ?_
      refine ite_some_elim h (fun _ he => by
        subst he; have r := addAddr_var2 hv2 hi1Flt hi1Ev (hb2 ▸ ha2) (hb1 ▸ ha1)
        exact ⟨r.1, by rw [BitVec.add_comm (resolveKey m x).off, r.2, BitVec.add_comm]⟩)
        fun hlt2 h => ?_
      cases h
      have heqv : v₁ = v₂ := Nat.le_antisymm (Nat.le_of_not_lt hlt2) (Nat.le_of_not_lt hlt1)
      subst heqv; rw [hb1] at ha1; rw [hb2] at ha2; refine ⟨⟨trivial, hi1Flt⟩, ?_⟩
      dsimp only [addrEval, addrBaseEval]
      rw [hi1Ev, show FKey.fev ρ (.imm 0#64 : FKey i64) = 0#64 from rfl, BitVec.zero_add,
        show (2#64 : BitVec 64) = 1#64 + 1#64 from rfl, BitVec.mul_add, BitVec.mul_one,
        bv_add4, ha1, ha2]
  · rw [ite_eq_right c5] at h; cases h
private theorem subAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffOk ρ next m)
    {x y : FKey i64} (hx : FKey.FLt next x) (hy : FKey.FLt next y) {ak : MemAddrKey}
    (h : subAddr m x y = some ak) :
    addrFLt next ak ∧ addrEval ρ ak = FKey.fev ρ x - FKey.fev ρ y := by
  obtain ⟨h1Flt, h1Ev⟩ := resolveKey_good hm hx; have h2Ev := (resolveKey_good hm hy).2
  dsimp only [subAddr] at h; refine ite_some_elim h (fun c he => ?_) (fun _ h => opt_none_ne_some h)
  subst he; have cp := (Bool.and_eq_true _ _).mp c
  have ha2 := ak_eval_of_const h2Ev (fkey64Beq_iff_eq.1 cp.1) (beq_iff_eq.1 cp.2)
  refine ⟨h1Flt, ?_⟩; dsimp only [addrEval, addrBaseEval] at h1Ev ⊢
  rw [BitVec.sub_eq_add_neg, ← BitVec.add_assoc, h1Ev, ha2, ← BitVec.sub_eq_add_neg]
private theorem scaleAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffOk ρ next m)
    {arg : FKey i64} (harg : FKey.FLt next arg) (d : BitVec 64) {ak : MemAddrKey}
    (h : scaleAddr m arg d = some ak) : addrFLt next ak ∧ addrEval ρ ak = FKey.fev ρ arg * d := by
  obtain ⟨haFlt, haEv⟩ := resolveKey_good hm harg; dsimp only [scaleAddr] at h
  have h0 : FKey.fev ρ (Arg.imm 0#64 : FKey i64) = 0#64 := rfl
  refine ite_some_elim h (fun cd0 he => by
    subst he; rw [beq_iff_eq.1 cd0, BitVec.mul_zero]
    exact ⟨⟨trivial, trivial⟩, addrEval_const_eq ρ 0#64⟩)
    fun _ h => ?_
  refine ite_some_elim h (fun cd1 he => by
    subst he; rw [beq_iff_eq.1 cd1, BitVec.mul_one]; exact ⟨haFlt, haEv⟩) fun _ h => ?_
  refine ite_some_elim h (fun c1 he => by
    subst he; have c1p := (Bool.and_eq_true _ _).mp c1
    have ha := ak_eval_of_const haEv (fkey64Beq_iff_eq.1 c1p.1) (beq_iff_eq.1 c1p.2)
    exact ⟨⟨trivial, trivial⟩, (addrEval_const_eq ρ _).trans (ha ▸ rfl)⟩) fun _ h => ?_
  refine ite_some_elim h (fun c2 he => by
    subst he; have ha := ak_eval_of_base0 haEv (fkey64Beq_iff_eq.1 c2)
    refine ⟨⟨trivial, haFlt.2⟩, ?_⟩; dsimp only [addrEval, addrBaseEval]
    rw [h0, BitVec.zero_add, ← BitVec.mul_assoc, ← BitVec.add_mul, ha]) fun _ h => ?_
  refine ite_some_elim h (fun c3 he => by
    subst he; have ha := ak_eval_of_scale0 haEv (beq_iff_eq.1 c3)
    obtain ⟨hiFlt, hiEv⟩ := resolveIdx_good hm haFlt.1; refine ⟨⟨trivial, hiFlt⟩, ?_⟩
    dsimp only [addrEval, addrBaseEval]; rw [hiEv, h0, BitVec.zero_add, ← BitVec.add_mul, ha])
    (fun _ h => opt_none_ne_some h)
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
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_twoPow, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (Nat.le_refl 2) (Nat.mod_lt _ (Nat.succ_pos 63)))]
private theorem BaseOffOk.stepBaseOff_same {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffOk ρ next m) {sig ts : List Ty} (code : OpCode sig ts)
    (kargs : Tup FKey sig) (heq : stepBaseOff next m code kargs = m)
    (args₂ : Tup (Arg Val) sig) (P : Tup Val ts → Prop) (hw : code.wp (vals args₂) P) :
    code.wp (vals args₂) (fun xs =>
      P xs ∧ BaseOffOk (fupdTup ρ next xs) (next + ts.length) (stepBaseOff next m code kargs)) := by
  rw [heq]; exact OpCode.wp_mono _ _ (fun xs h => ⟨h, hm.upd_fupdTup xs⟩) hw
private theorem stepBaseOff_eq_m_of_ne (next : Nat) (m : BaseOffMap) {sig ts : List Ty}
    (code : OpCode sig ts) (kargs : Tup FKey sig)
    (h2 : ¬ (sig = [i64, i64] ∧ ts = [i64])) (h1 : ¬ (sig = [i64] ∧ ts = [i64]))
    (h32 : ¬ (sig = [.bits 32] ∧ ts = [i64])) : stepBaseOff next m code kargs = m := by
  dsimp only [stepBaseOff]
  by_cases hs2 : sig = [i64, i64]
  · rw [dite_eq_left hs2, dite_eq_right (fun ht => h2 ⟨hs2, ht⟩)]
  · rw [dite_eq_right hs2]
    by_cases hs1 : sig = [i64]
    · rw [dite_eq_left hs1, dite_eq_right (fun ht => h1 ⟨hs1, ht⟩)]
    · rw [dite_eq_right hs1]
      by_cases hs32 : sig = [.bits 32]
      · rw [dite_eq_left hs32, dite_eq_right (fun ht => h32 ⟨hs32, ht⟩)]
      · rw [dite_eq_right hs32]
public theorem stepBaseOff_good (ρ : FEnv) (next : Nat) (m : BaseOffMap)
    (hm : BaseOffOk ρ next m) {sig ts : List Ty} (code : OpCode sig ts)
    (kargs : Tup FKey sig) (hklt : TupFLt next kargs)
    (args₂ : Tup (Arg Val) sig) (hvals : tupFev ρ kargs = vals args₂)
    (P : Tup Val ts → Prop) (hw : code.wp (vals args₂) P) :
    code.wp (vals args₂) (fun xs =>
      P xs ∧ BaseOffOk (fupdTup ρ next xs) (next + ts.length) (stepBaseOff next m code kargs)) := by
  by_cases h2 : sig = [i64, i64] ∧ ts = [i64]
  · rcases h2 with ⟨rfl, rfl⟩; rcases kargs with ⟨x, y, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    rcases hklt with ⟨hx, hy, _⟩; dsimp only [tupFev, vals] at hvals
    have hxa : FKey.fev ρ x = a₂.val := congrArg Prod.fst hvals
    have hyb : FKey.fev ρ y = b₂.val := congrArg (fun p => p.2.1) hvals
    have hst : stepBaseOff next m code (x, y, ()) = stepBaseOff2 next m code x y := rfl
    by_cases hadd : code = .add i64
    · subst hadd; dsimp only [vals] at hw ⊢; rw [OpCode.wp_add] at hw ⊢
      refine ⟨hw, ?_⟩; rw [hst]; dsimp only [stepBaseOff2, lift2, fupdTup]
      exact hm.insertAddrOpt _ fun _ hak =>
        have hr := addAddr_good hm hx hy hak; ⟨hr.1, by rw [hr.2, hxa, hyb]⟩
    · by_cases hsub : code = .sub i64
      · subst hsub; dsimp only [vals] at hw ⊢; rw [OpCode.wp_sub] at hw ⊢
        refine ⟨hw, ?_⟩; rw [hst]; dsimp only [stepBaseOff2, lift2, fupdTup]
        exact hm.insertAddrOpt _ fun _ hak =>
          have hr := subAddr_good hm hx hy hak; ⟨hr.1, by rw [hr.2, hxa, hyb]⟩
      · by_cases hmul : code = .mul i64
        · subst hmul; dsimp only [vals] at hw ⊢; rw [OpCode.wp_mul] at hw ⊢
          refine ⟨hw, ?_⟩; rw [hst]; dsimp only [stepBaseOff2, lift2, fupdTup]
          cases y with
          | imm d => exact hm.insertAddrOpt _ fun _ hak =>
              have hr := scaleAddr_good hm hx d hak; ⟨hr.1, by rw [hr.2, hxa, ← hyb]; rfl⟩
          | var _ => cases x with
            | imm d => exact hm.insertAddrOpt _ fun _ hak =>
                have hr := scaleAddr_good hm hy d hak
                ⟨hr.1, by rw [hr.2, hyb, ← hxa]; exact BitVec.mul_comm _ _⟩
            | var _ => exact hm.upd_fupd _
        · by_cases hshl : code = .shl i64
          · subst hshl; dsimp only [vals] at hw ⊢; rw [OpCode.wp_shl] at hw ⊢
            refine ⟨hw, ?_⟩; rw [hst]; dsimp only [stepBaseOff2, lift2, fupdTup]
            cases y with
            | imm d => exact hm.insertAddrOpt _ fun _ hak =>
                have hr := scaleAddr_good hm hx (BitVec.twoPow 64 (d.toNat % 64)) hak
                ⟨hr.1, by rw [hr.2, hxa, bv64_shiftLeft_eq_mul_twoPow, ← hyb]; rfl⟩
            | var _ => exact hm.upd_fupd _
          · refine hm.stepBaseOff_same code _ ?_ (a₂, b₂, ()) P hw
            rw [hst]; dsimp only [stepBaseOff2]
            rw [ite_eq_right hadd, ite_eq_right hsub, ite_eq_right hmul, ite_eq_right hshl]
  · by_cases h1 : sig = [i64] ∧ ts = [i64]
    · rcases h1 with ⟨rfl, rfl⟩; rcases kargs with ⟨x, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
      rcases hklt with ⟨hx, _⟩; dsimp only [tupFev, vals] at hvals
      have hxa : FKey.fev ρ x = a₂.val := congrArg Prod.fst hvals
      by_cases hcopy : code = .copy i64
      · subst hcopy; obtain ⟨hakFlt, hakEv, hiFlt, hiEv⟩ := resolveEntry_good hm hx
        dsimp only [vals] at hw ⊢; rw [OpCode.wp_copy] at hw ⊢
        exact ⟨hw, hm.insert_old _ hakFlt (hakEv.trans hxa) hiFlt (hiEv.trans hxa)⟩
      · refine hm.stepBaseOff_same code _ ?_ (a₂, ()) P hw
        dsimp only [stepBaseOff]
        rw [dite_eq_right (fun h => nomatch h), dite_eq_left rfl, dite_eq_left rfl,
          ite_eq_right hcopy]
    · by_cases h32 : sig = [.bits 32] ∧ ts = [i64]
      · rcases h32 with ⟨rfl, rfl⟩; rcases kargs with ⟨x, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
        rcases hklt with ⟨hx, _⟩; dsimp only [tupFev, vals] at hvals
        have hxa : FKey.fev ρ x = a₂.val := congrArg Prod.fst hvals
        have insIdx (v : Val i64) (ik : IdxKey) (hif : idxKeyFLt (next + 1) ik)
            (hie : idxKeyEval (fupd ρ next v) ik = v) := hm.insert_next v (e := ⟨.var next, ik⟩)
          ⟨Nat.lt_succ_self next, trivial⟩
          ((addrEval_var_eq (fupd ρ next v) next).trans (fupd_eq ρ next v)) hif hie
        by_cases hz : code = .zext 32 64
        · subst hz; dsimp only [vals] at hw ⊢; rw [OpCode.wp_zext] at hw ⊢
          refine ⟨hw, insIdx _ _ hx.mono ?_⟩
          dsimp only [idxKeyEval]; rw [FKey.fev_fupd _ hx, hxa]
        · by_cases hsx : code = .sext 32 64
          · subst hsx; dsimp only [vals] at hw ⊢; rw [OpCode.wp_sext] at hw ⊢
            refine ⟨hw, insIdx _ _ hx.mono ?_⟩
            dsimp only [idxKeyEval]; rw [FKey.fev_fupd _ hx, hxa]
          · refine hm.stepBaseOff_same code _ ?_ (a₂, ()) P hw
            dsimp only [stepBaseOff]
            rw [dite_eq_right (fun h => nomatch h), dite_eq_right (fun h => nomatch h),
              dite_eq_left rfl, dite_eq_left rfl, ite_eq_right hz, ite_eq_right hsx]
      · exact hm.stepBaseOff_same code kargs (stepBaseOff_eq_m_of_ne next m code kargs h2 h1 h32)
          args₂ P hw

/-! ## 2c. `GatherMapOk`, `computeLetGather_sound`, and `matchGather_sound` -/

@[expose] public def ByteTermMem (ρ : FEnv) (mem : Mem 64) (t : ByteTerm) (b : BitVec 8) : Prop :=
  addrEval ρ t.ak = FKey.fev ρ t.ptrArg ∧ loadVal mem (.bits 8) (addrEval ρ t.ak) = some b
@[expose] public def TermsVal (ρ : FEnv) (mem : Mem 64) (inD n : Nat) (ts : List ByteTerm)
    (v : BitVec n) : Prop :=
  (∀ t ∈ ts, 8 * (t.pos + 1) ≤ n ∧ addrFLt inD t.ak ∧ FKey.FLt inD t.ptrArg ∧
    ∃ b : BitVec 8, ByteTermMem ρ mem t b) ∧
  (∀ i, i < n →
    Option.casesOn (ts.find? (fun t => t.pos == i / 8)) (v.getLsbD i = false)
      (fun t => ∃ b : BitVec 8, ByteTermMem ρ mem t b ∧ v.getLsbD i = b.getLsbD (i % 8)))
@[expose] public def GatherMapOk (ρ : FEnv) (mem : Mem 64) (inD : Nat)
    (gm : Trie GatherEntry) : Prop :=
  ∀ lvl ge, gm.find? lvl = some ge →
    lvl < inD ∧ TermsVal ρ mem inD ge.bits ge.terms (ρ (.bits ge.bits) lvl)
public theorem GatherMapOk.empty (ρ : FEnv) (mem : Mem 64) (inD : Nat) :
    GatherMapOk ρ mem inD .empty := fun _ _ h => opt_none_ne_some h
private theorem ByteTermMem.fupd {ρ : FEnv} {mem : Mem 64} {inD : Nat} {u : Ty} (v : Val u)
    {t : ByteTerm} {b : BitVec 8} (hak : addrFLt inD t.ak) (hptr : FKey.FLt inD t.ptrArg)
    (hm : ByteTermMem ρ mem t b) : ByteTermMem (fupd ρ inD v) mem t b :=
  ⟨by rw [addrEval_fupd v hak, FKey.fev_fupd v hptr, hm.1], by rw [addrEval_fupd v hak]; exact hm.2⟩
private theorem ByteTermMem.fupdTup {ρ : FEnv} {mem : Mem 64} {inD : Nat} {ts : List Ty}
    (xs : Tup Val ts) {t : ByteTerm} {b : BitVec 8}
    (hak : addrFLt inD t.ak) (hptr : FKey.FLt inD t.ptrArg)
    (hm : ByteTermMem ρ mem t b) : ByteTermMem (fupdTup ρ inD xs) mem t b :=
  ⟨by rw [addrEval_fupdTup xs hak, FKey.fev_fupdTup xs hptr, hm.1],
   by rw [addrEval_fupdTup xs hak]; exact hm.2⟩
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
      rw [hfind] at hi'; obtain ⟨b, hb, hbit⟩ := hi'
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
      rw [hfind] at hi'; obtain ⟨b, hb, hbit⟩ := hi'
      have htmem := ht.1 t (List.mem_of_find?_eq_some hfind)
      exact ⟨b, hb.fupdTup xs htmem.2.1 htmem.2.2.1, hbit⟩
public theorem GatherMapOk.upd_fupd {ρ : FEnv} {mem : Mem 64} {inD : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapOk ρ mem inD gm) {u : Ty} (v : Val u) :
    GatherMapOk (fupd ρ inD v) mem (inD + 1) gm := fun lvl ge hfind => by
  obtain ⟨hlt, ht⟩ := hgm lvl ge hfind
  exact ⟨Nat.lt_succ_of_lt hlt, by rw [fupd_ne ρ v (Nat.ne_of_lt hlt)]; exact ht.fupd v⟩
public theorem GatherMapOk.upd_fupdTup {ρ : FEnv} {mem : Mem 64} {inD : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapOk ρ mem inD gm) {ts : List Ty} (xs : Tup Val ts) :
    GatherMapOk (fupdTup ρ inD xs) mem (inD + ts.length) gm := fun lvl ge hfind => by
  obtain ⟨hlt, ht⟩ := hgm lvl ge hfind
  exact ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _),
    by rw [fupdTup_lt ρ xs hlt]; exact ht.fupdTup xs⟩
public theorem GatherMapOk.insert_next {ρ : FEnv} {mem : Mem 64} {inD : Nat}
    {gm : Trie GatherEntry} (hgm : GatherMapOk ρ mem inD gm)
    {ge : GatherEntry} (v : Val (.bits ge.bits)) (ht : TermsVal ρ mem inD ge.bits ge.terms v) :
    GatherMapOk (fupd ρ inD v) mem (inD + 1) (gm.insert inD ge) := by
  intro lvl ge' hfind
  by_cases heql : lvl = inD
  · subst heql; rw [Trie.find?_insert_self] at hfind; cases hfind
    exact ⟨Nat.lt_succ_self _, by rw [fupd_eq]; exact ht.fupd v⟩
  · rw [Trie.find?_insert_ne _ _ heql] at hfind; exact (hgm.upd_fupd v) lvl ge' hfind
private theorem resolveGatherArg_sound {Γ : List Ty} {inVs : List ((t : Ty) × Val t)}
    {ρ : FEnv} {mem : Mem 64} {inD n : Nat} {gm : Trie GatherEntry}
    (hΓ : CtxTypes Γ inVs) (hρ : EnvFEnv ρ inD inVs) (hgm : GatherMapOk ρ mem inD gm)
    {a : Arg K (.bits n)} {av : Arg Val (.bits n)} {ts : List ByteTerm}
    (hc : checkArg Γ (.bits n) a = true) (hda : denoteArg inVs a = some av)
    (hr : resolveGatherArg gm inD n a = some ts) : TermsVal ρ mem inD n ts av.val := by
  cases a with
  | imm c =>
    dsimp only [resolveGatherArg] at hr
    refine ite_some_elim hr (fun h0 he => ?_) (fun _ h => opt_none_ne_some h)
    subst he; cases hda; have hc0 := beq_iff_eq.1 h0; subst hc0
    exact ⟨(fun _ h => (List.not_mem_nil h).elim), (fun _ _ => BitVec.getLsbD_zero)⟩
  | var idx =>
    obtain ⟨v, hget, _⟩ := ctxTypes_listGet? hΓ (checkArg_eq_true_iff.mp hc)
    have hlk : lookupV inVs (.bits n) idx = some v := by
      dsimp only [lookupV]; rw [hget]; exact PassFlatKit.castTy_self _ _
    dsimp only [denoteArg] at hda; rw [hlk] at hda; cases hda
    have hρv := (hρ.2 (.bits n) idx v hlk).2
    dsimp only [resolveGatherArg] at hr
    cases hf : gm.find? (inD - 1 - idx) with
    | none => rw [hf] at hr; cases hr
    | some ge =>
      rw [hf] at hr; dsimp only at hr
      refine ite_some_elim hr (fun hbits he => ?_) (fun _ h => opt_none_ne_some h)
      subst he; have hb := beq_iff_eq.1 hbits
      have htv := (hgm _ _ hf).2; cases ge with | mk bits terms =>
        dsimp only at hb htv; subst hb; rwa [hρv] at htv
private theorem find?_filter_of_forall {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x, p x = true → q x = true) : (l.filter q).find? p = l.find? p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    cases hqx : q x with
    | true =>
      rw [ite_eq_left rfl, List.find?_cons, List.find?_cons]
      cases p x with | false => exact ih | true => rfl
    | false =>
      rw [ite_eq_right Bool.false_ne_true, List.find?_cons]
      have hpx : p x = false :=
        Bool.eq_false_iff.mpr fun hp => Bool.false_ne_true (hqx.symm.trans (h x hp))
      rw [hpx]; exact ih
private theorem bv_getLsbD_of_ge {m : Nat} (x : BitVec m) {i : Nat} (h : m ≤ i) :
    x.getLsbD i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (Nat.succ_pos 1) h))
private theorem find?_map_shiftPos (k p : Nat) (ts : List ByteTerm) :
    (ts.map fun t => { t with pos := t.pos + k }).find? (fun t => t.pos == p) =
      (if k ≤ p then ts.find? (fun t => t.pos == p - k) else none).map
        (fun t => { t with pos := t.pos + k }) := by
  induction ts with
  | nil =>
    by_cases hk : k ≤ p
    · rw [ite_eq_left hk]; rfl
    · rw [ite_eq_right hk]; rfl
  | cons t ts ih =>
    rw [List.map_cons, List.find?_cons]
    by_cases hk : k ≤ p
    · rw [ite_eq_left hk] at ih ⊢; rw [List.find?_cons]
      have heq : (t.pos + k == p) = (t.pos == p - k) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact ⟨fun h => Nat.eq_sub_of_add_eq h, fun h => by rw [h, Nat.sub_add_cancel hk]⟩
      dsimp only; rw [heq]
      cases t.pos == p - k with | false => exact ih | true => rfl
    · rw [ite_eq_right hk] at ih ⊢
      have hne : (t.pos + k == p) = false :=
        beq_false_of_ne fun h => hk (h ▸ Nat.le_add_left k t.pos)
      dsimp only; rw [hne]; exact ih
private theorem getLsbD_byteMaskFF {n : Nat} {c : BitVec n} {p r : Nat}
    (hr : r < 8) (hn : 8 * (p + 1) ≤ n)
    (hm : ((c >>> (8 * p)) &&& BitVec.ofNat n 255) == BitVec.ofNat n 255) :
    c.getLsbD (8 * p + r) = true := by
  have hget := congrArg (fun bv => bv.getLsbD r) (beq_iff_eq.1 hm)
  have hir : r < n := Nat.lt_of_lt_of_le hr
    (Nat.le_trans (Nat.le_mul_of_pos_right 8 (Nat.succ_pos p)) hn)
  have h255 : (BitVec.ofNat n 255).getLsbD r = true := by
    rw [BitVec.getLsbD_ofNat, decide_eq_true hir, Bool.true_and]; exact testBit_255 hr
  rw [BitVec.getLsbD_and, h255, Bool.and_true, BitVec.getLsbD_ushiftRight] at hget
  exact hget
private theorem find?_none_of_lt {ts : List ByteTerm} {p : Nat}
    (h : ∀ t ∈ ts, t.pos < p) : ts.find? (fun t => t.pos == p) = none := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hne : (t.pos == p) = false := beq_false_of_ne (Nat.ne_of_lt (h t List.mem_cons_self))
    dsimp only [List.find?_cons]; rw [hne]
    exact ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
private theorem mem_pos_of_find? {ts : List ByteTerm} {p : Nat} {t : ByteTerm}
    (h : ts.find? (fun t => t.pos == p) = some t) : t ∈ ts ∧ t.pos = p := by
  induction ts with
  | nil => cases h
  | cons x xs ih =>
    dsimp only [List.find?] at h
    cases hx : (x.pos == p) with
    | true => rw [hx] at h; cases h; exact ⟨List.mem_cons_self, beq_iff_eq.1 hx⟩
    | false => rw [hx] at h; obtain ⟨hm, hp⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, hp⟩
private theorem disjointBytePos_not_both {tsA tsB : List ByteTerm}
    (hdj : disjointBytePos tsA tsB = true) {p : Nat} {ta tb : ByteTerm}
    (ha : tsA.find? (fun t => t.pos == p) = some ta)
    (hb : tsB.find? (fun t => t.pos == p) = some tb) : False := by
  obtain ⟨hma, hpa⟩ := mem_pos_of_find? ha; obtain ⟨hmb, hpb⟩ := mem_pos_of_find? hb
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 hdj ta hma) tb hmb
  exact bne_iff_ne.1 h1 (hpa.trans hpb.symm)
private theorem termsVal_and_mask {ρ : FEnv} {mem : Mem 64} {inD n : Nat}
    {ts : List ByteTerm} {v c : BitVec n} (ht : TermsVal ρ mem inD n ts v)
    (hmask : ts.all
      (fun t => ((c >>> (8 * t.pos)) &&& BitVec.ofNat n 255) == BitVec.ofNat n 255) = true) :
    TermsVal ρ mem inD n ts (v &&& c) := by
  refine ⟨ht.1, fun i hi => ?_⟩
  rw [BitVec.getLsbD_and]; have ht' := ht.2 i hi
  cases hfind : ts.find? (fun t => t.pos == i / 8) with
  | none => rw [hfind] at ht'; rw [ht', Bool.false_and]
  | some t0 =>
    rw [hfind] at ht'; obtain ⟨b, hb, hbit⟩ := ht'
    obtain ⟨hm0, hpos⟩ := mem_pos_of_find? hfind
    have hcbit : c.getLsbD (8 * t0.pos + i % 8) = true :=
      getLsbD_byteMaskFF (Nat.mod_lt i (Nat.succ_pos 7)) (ht.1 t0 hm0).1
        (List.all_eq_true.1 hmask t0 hm0)
    rw [hpos, Nat.div_add_mod i 8] at hcbit
    exact ⟨b, hb, by rw [hbit, hcbit, Bool.and_true]⟩
private theorem termsVal_or_disjoint {ρ : FEnv} {mem : Mem 64} {inD n : Nat}
    {tsA tsB : List ByteTerm} {va vb : BitVec n}
    (htA : TermsVal ρ mem inD n tsA va) (htB : TermsVal ρ mem inD n tsB vb)
    (hdj : disjointBytePos tsA tsB = true) :
    TermsVal ρ mem inD n (tsA ++ tsB) (va ||| vb) := by
  refine ⟨fun t ht => (List.mem_append.1 ht).elim (htA.1 t) (htB.1 t), fun i hi => ?_⟩
  rw [BitVec.getLsbD_or, List.find?_append]; have hA := htA.2 i hi; have hB := htB.2 i hi
  cases hfa : tsA.find? (fun t => t.pos == i / 8) with
  | none =>
    rw [hfa] at hA; dsimp only [Option.or]
    cases hfb : tsB.find? (fun t => t.pos == i / 8) with
    | none => rw [hfb] at hB; rw [hA, hB]; rfl
    | some tb =>
      rw [hfb] at hB; obtain ⟨b, hb, hbit⟩ := hB; exact ⟨b, hb, by rw [hA, Bool.false_or, hbit]⟩
  | some ta =>
    rw [hfa] at hA; obtain ⟨b, hb, hbit⟩ := hA; dsimp only [Option.or]
    cases hfb : tsB.find? (fun t => t.pos == i / 8) with
    | none => rw [hfb] at hB; exact ⟨b, hb, by rw [hB, Bool.or_false, hbit]⟩
    | some tb => exact absurd (disjointBytePos_not_both hdj hfa hfb) False.elim
private theorem getLsbD_disjoint_of_termsVal {ρ : FEnv} {mem : Mem 64} {inD n : Nat}
    {tsA tsB : List ByteTerm} {va vb : BitVec n}
    (htA : TermsVal ρ mem inD n tsA va) (htB : TermsVal ρ mem inD n tsB vb)
    (hdj : disjointBytePos tsA tsB = true) :
    ∀ i, i < n → !(va.getLsbD i && vb.getLsbD i) = true := by
  intro i hi; have hA := htA.2 i hi; have hB := htB.2 i hi
  cases hfa : tsA.find? (fun t => t.pos == i / 8) with
  | none => rw [hfa] at hA; rw [hA]; rfl
  | some ta =>
    cases hfb : tsB.find? (fun t => t.pos == i / 8) with
    | none => rw [hfb] at hB; rw [hB, Bool.and_false]; rfl
    | some tb => exact absurd (disjointBytePos_not_both hdj hfa hfb) False.elim
private def ComputeSoundGoal (Γ : List Ty) (inVs : List ((t : Ty) × Val t))
    (ρ : FEnv) (mem : Mem 64) (inD : Nat) (gm : Trie GatherEntry)
    {as ts : List Ty} (code : OpCode as ts) : Prop :=
  ∀ (args : Tup (Arg K) as) (avs : Tup (Arg Val) as) {ge : GatherEntry},
    checkArgs Γ args = true → denoteArgs inVs args = some avs →
    computeLetGather gm inD code args = some ge →
    ∃ (h : ts = [.bits ge.bits]) (res : BitVec ge.bits),
      (∀ P : Tup Val ts → Prop, OpCode.wp code (vals avs) P ↔ P (h.symm ▸ (res, ()))) ∧
      TermsVal ρ mem inD ge.bits ge.terms res
private theorem computeSound_none {Γ : List Ty} {inVs : List ((t : Ty) × Val t)}
    {ρ : FEnv} {mem : Mem 64} {inD : Nat} {gm : Trie GatherEntry}
    {as ts : List Ty} (code : OpCode as ts)
    (h : ∀ args, computeLetGather gm inD code args = none) :
    ComputeSoundGoal Γ inVs ρ mem inD gm code :=
  fun args _ _ _ _ hc => opt_none_ne_some ((h args).symm.trans hc)
private theorem computeLetGather_sound_core {Γ : List Ty} {inVs : List ((t : Ty) × Val t)}
    {ρ : FEnv} {mem : Mem 64} {inD : Nat} {gm : Trie GatherEntry}
    (hΓ : CtxTypes Γ inVs) (hρ : EnvFEnv ρ inD inVs) (hgm : GatherMapOk ρ mem inD gm)
    {as ts : List Ty} (code : OpCode as ts) : ComputeSoundGoal Γ inVs ρ mem inD gm code := by
  cases code with
  | copy t =>
    intro args avs ge hca hda hc; cases t with
    | bool | float _ | pair _ _ => cases hc
    | bits n =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [checkArgs] at hca; rw [Bool.and_true] at hca
      dsimp only [denoteArgs] at hda
      cases hda1 : denoteArg inVs a with
      | none => rw [hda1] at hda; cases hda
      | some av =>
        rw [hda1] at hda; cases hda; dsimp only [computeLetGather] at hc
        cases hr : resolveGatherArg gm inD n a with
        | none => rw [hr] at hc; cases hc
        | some _ =>
          rw [hr] at hc; cases hc
          exact ⟨rfl, av.val, fun P => by dsimp only [vals]; rw [OpCode.wp_copy],
            resolveGatherArg_sound hΓ hρ hgm hca hda1 hr⟩
  | zext m n =>
    intro args avs ge hca hda hc; rcases args with ⟨a, ⟨⟩⟩
    dsimp only [computeLetGather] at hc
    by_cases hmn : m ≤ n
    · rw [ite_eq_left hmn] at hc
      dsimp only [checkArgs] at hca; rw [Bool.and_true] at hca; dsimp only [denoteArgs] at hda
      cases hda1 : denoteArg inVs a with
      | none => rw [hda1] at hda; cases hda
      | some av =>
        rw [hda1] at hda; cases hda
        cases hr : resolveGatherArg gm inD m a with
        | none => rw [hr] at hc; cases hc
        | some ts' =>
          rw [hr] at hc; cases hc
          have ht := resolveGatherArg_sound hΓ hρ hgm hca hda1 hr
          refine ⟨rfl, av.val.setWidth n, fun P => by dsimp only [vals]; rw [OpCode.wp_zext],
            fun t htmem => ?_, fun i hi => ?_⟩
          · obtain ⟨h1, h2, h3, h4⟩ := ht.1 t htmem; exact ⟨Nat.le_trans h1 hmn, h2, h3, h4⟩
          · rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
            by_cases him : i < m
            · exact ht.2 i him
            · rw [find?_none_of_lt (fun t hm => lt_div8_of_mul8_le (ht.1 t hm).1 him)]
              exact bv_getLsbD_of_ge av.val (Nat.le_of_not_lt him)
    · rw [ite_eq_right hmn] at hc; cases hc
  | trunc m n =>
    intro args avs ge hca hda hc; rcases args with ⟨a, ⟨⟩⟩; dsimp only [computeLetGather] at hc
    by_cases hcond : (n ≤ m && n % 8 == 0) = true
    · rw [ite_eq_left hcond] at hc; have hcp := (Bool.and_eq_true _ _).mp hcond
      have hnm : n ≤ m := of_decide_eq_true hcp.1; have hn8 : n % 8 = 0 := beq_iff_eq.1 hcp.2
      dsimp only [checkArgs] at hca; rw [Bool.and_true] at hca; dsimp only [denoteArgs] at hda
      cases hda1 : denoteArg inVs a with
      | none => rw [hda1] at hda; cases hda
      | some av =>
        rw [hda1] at hda; cases hda
        cases hr : resolveGatherArg gm inD m a with
        | none => rw [hr] at hc; cases hc
        | some ts' =>
          rw [hr] at hc; dsimp only at hc
          by_cases hemp : (ts'.filter fun t => decide (8 * (t.pos + 1) ≤ n)).isEmpty = true
          · rw [ite_eq_left hemp] at hc; cases hc
          · rw [ite_eq_right hemp] at hc; cases hc
            have ht := resolveGatherArg_sound hΓ hρ hgm hca hda1 hr
            refine ⟨rfl, av.val.setWidth n, fun P => by dsimp only [vals]; rw [OpCode.wp_trunc],
              fun t htmem => ?_, fun i hi => ?_⟩
            · rw [List.mem_filter] at htmem; obtain ⟨_, h2, h3, h4⟩ := ht.1 t htmem.1
              exact ⟨of_decide_eq_true htmem.2, h2, h3, h4⟩
            · rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
              have hff : (ts'.filter fun t => decide (8 * (t.pos + 1) ≤ n)).find?
                  (fun t => t.pos == i / 8) = ts'.find? (fun t => t.pos == i / 8) :=
                find?_filter_of_forall _ _ ts' fun t hp => by
                  have hpos := beq_iff_eq.1 hp
                  have hdiv : i / 8 < n / 8 :=
                    Nat.div_lt_of_lt_mul
                      (by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn8)]; exact hi)
                  exact decide_eq_true (by
                    rw [hpos, ← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn8)]
                    exact Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hdiv))
              rw [hff]; exact ht.2 i (Nat.lt_of_lt_of_le hi hnm)
    · rw [ite_eq_right hcond] at hc; cases hc
  | shl t =>
    intro args avs ge hca hda hc; cases t with
    | bool | float _ | pair _ _ => cases hc
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩; cases b with
      | var _ => cases hc
      | imm c =>
        dsimp only [computeLetGather] at hc
        by_cases hn0 : 0 < n
        · rw [ite_eq_left hn0] at hc
          by_cases hm8 : (c.toNat % n % 8 == 0) = true
          · rw [ite_eq_left hm8] at hc
            have hmod8 : c.toNat % n % 8 = 0 := beq_iff_eq.1 hm8
            dsimp only [checkArgs] at hca; rw [Bool.and_true, Bool.and_eq_true] at hca
            dsimp only [denoteArgs] at hda
            cases hda1 : denoteArg inVs a with
            | none => rw [hda1] at hda; cases hda
            | some av =>
              rw [hda1] at hda; dsimp only [denoteArg] at hda; cases hda
              cases hr : resolveGatherArg gm inD n a with
              | none => rw [hr] at hc; cases hc
              | some ts' =>
                rw [hr] at hc; dsimp only at hc
                refine ite_some_elim hc (fun hall he => ?_) (fun _ h => opt_none_ne_some h)
                subst he; have ht := resolveGatherArg_sound hΓ hρ hgm hca.1 hda1 hr
                let sh := c.toNat % n; let k := sh / 8
                have hsh8k : 8 * k = sh := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod8)
                refine ⟨rfl, av.val <<< sh,
                  fun P => by dsimp only [vals, Arg.val]; rw [OpCode.wp_shl]; rfl,
                  fun t htmem => ?_, fun i hi => ?_⟩
                · rw [List.mem_map] at htmem; obtain ⟨t0, ht0, rfl⟩ := htmem
                  obtain ⟨_, h2, h3, h4⟩ := ht.1 t0 ht0
                  exact ⟨of_decide_eq_true (List.all_eq_true.1 hall t0 ht0), h2, h3, h4⟩
                · rw [BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and,
                    find?_map_shiftPos k (i / 8) ts']
                  by_cases hlt : i < sh
                  · have hkdiv : ¬ k ≤ i / 8 := Nat.not_le_of_gt (mul8_lt_of_div (hsh8k.symm ▸ hlt))
                    rw [decide_eq_true hlt, Bool.not_true, Bool.false_and, ite_eq_right hkdiv]; rfl
                  · have hge : sh ≤ i := Nat.le_of_not_lt hlt
                    have hkdiv : k ≤ i / 8 :=
                      (Nat.le_div_iff_mul_le (Nat.succ_pos 7)).mpr
                        (Nat.mul_comm k 8 ▸ hsh8k.symm ▸ hge)
                    rw [decide_eq_false hlt, Bool.not_false, Bool.true_and, ite_eq_left hkdiv]
                    have hsub : i - sh < n := Nat.lt_of_le_of_lt (Nat.sub_le i sh) hi
                    have hi_eq : i = (i - sh) + 8 * k := by rw [hsh8k, Nat.sub_add_cancel hge]
                    have hdiv : i / 8 - k = (i - sh) / 8 := by
                      conv =>
                        lhs
                        rw [hi_eq, Nat.mul_comm 8 k, Nat.add_mul_div_right _ _ (Nat.succ_pos 7)]
                      exact Nat.add_sub_cancel _ k
                    have hmod : i % 8 = (i - sh) % 8 := by
                      conv => lhs; rw [hi_eq, Nat.mul_comm 8 k, Nat.add_mul_mod_self_right]
                    rw [hdiv]; have ht' := ht.2 (i - sh) hsub
                    cases hfind : ts'.find? (fun t => t.pos == (i - sh) / 8) with
                    | none => rw [hfind] at ht'; exact ht'
                    | some t0 =>
                      rw [hfind] at ht'; obtain ⟨b, hb, hbit⟩ := ht'
                      exact ⟨b, hb, hbit.trans (congrArg b.getLsbD hmod.symm)⟩
          · rw [ite_eq_right hm8] at hc; cases hc
        · rw [ite_eq_right hn0] at hc; cases hc
  | and t =>
    intro args avs ge hca hda hc; cases t with
    | bool | float _ | pair _ _ => cases hc
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [checkArgs] at hca
      rw [Bool.and_true, Bool.and_eq_true] at hca; dsimp only [denoteArgs] at hda
      dsimp only [computeLetGather] at hc
      cases b with
      | imm c =>
        dsimp only at hc
        cases hda1 : denoteArg inVs a with
        | none => rw [hda1] at hda; cases hda
        | some av =>
          rw [hda1] at hda; dsimp only [denoteArg] at hda; cases hda
          cases hr : resolveGatherArg gm inD n a with
          | none => rw [hr] at hc; cases hc
          | some ts' =>
            rw [hr] at hc; dsimp only at hc
            refine ite_some_elim hc (fun hmask he => ?_) (fun _ h => opt_none_ne_some h)
            subst he
            exact ⟨rfl, av.val &&& c,
              fun P => by dsimp only [vals, Arg.val]; rw [OpCode.wp_and]; rfl,
              termsVal_and_mask (resolveGatherArg_sound hΓ hρ hgm hca.1 hda1 hr) hmask⟩
      | var idx =>
        cases a with
        | var _ => cases hc
        | imm c =>
          dsimp only at hc
          cases hdb : denoteArg inVs (.var idx) with
          | none => rw [hdb] at hda; cases hda
          | some bv =>
            rw [hdb] at hda; dsimp only [denoteArg] at hda; cases hda
            cases hr : resolveGatherArg gm inD n (.var idx) with
            | none => rw [hr] at hc; cases hc
            | some ts' =>
              rw [hr] at hc; dsimp only at hc
              refine ite_some_elim hc (fun hmask he => ?_) (fun _ h => opt_none_ne_some h)
              subst he
              exact ⟨rfl, c &&& bv.val,
                fun P => by dsimp only [vals, Arg.val]; rw [OpCode.wp_and]; rfl,
                BitVec.and_comm bv.val c ▸
                  termsVal_and_mask (resolveGatherArg_sound hΓ hρ hgm hca.2 hdb hr) hmask⟩
  | or t =>
    intro args avs ge hca hda hc; cases t with
    | bool | float _ | pair _ _ => cases hc
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [checkArgs] at hca
      rw [Bool.and_true, Bool.and_eq_true] at hca; dsimp only [denoteArgs] at hda
      cases hda1 : denoteArg inVs a with
      | none => rw [hda1] at hda; cases hda
      | some av =>
        cases hdb1 : denoteArg inVs b with
        | none => rw [hda1, hdb1] at hda; cases hda
        | some bv =>
          rw [hda1, hdb1] at hda; cases hda; dsimp only [computeLetGather] at hc
          cases hra : resolveGatherArg gm inD n a with
          | none => rw [hra] at hc; cases hc
          | some tsA =>
            cases hrb : resolveGatherArg gm inD n b with
            | none => rw [hra, hrb] at hc; cases hc
            | some tsB =>
              rw [hra, hrb] at hc; dsimp only at hc
              refine ite_some_elim hc (fun hdj he => ?_) (fun _ h => opt_none_ne_some h)
              subst he
              exact ⟨rfl, av.val ||| bv.val, fun P => by dsimp only [vals]; rw [OpCode.wp_or]; rfl,
                termsVal_or_disjoint (resolveGatherArg_sound hΓ hρ hgm hca.1 hda1 hra)
                  (resolveGatherArg_sound hΓ hρ hgm hca.2 hdb1 hrb) hdj⟩
  | add t =>
    intro args avs ge hca hda hc; cases t with
    | bool | float _ | pair _ _ => cases hc
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [checkArgs] at hca
      rw [Bool.and_true, Bool.and_eq_true] at hca; dsimp only [denoteArgs] at hda
      cases hda1 : denoteArg inVs a with
      | none => rw [hda1] at hda; cases hda
      | some av =>
        cases hdb1 : denoteArg inVs b with
        | none => rw [hda1, hdb1] at hda; cases hda
        | some bv =>
          rw [hda1, hdb1] at hda; cases hda; dsimp only [computeLetGather] at hc
          cases hra : resolveGatherArg gm inD n a with
          | none => rw [hra] at hc; cases hc
          | some tsA =>
            cases hrb : resolveGatherArg gm inD n b with
            | none => rw [hra, hrb] at hc; cases hc
            | some tsB =>
              rw [hra, hrb] at hc; dsimp only at hc
              refine ite_some_elim hc (fun hdj he => ?_) (fun _ h => opt_none_ne_some h)
              subst he
              have htA := resolveGatherArg_sound hΓ hρ hgm hca.1 hda1 hra
              have htB := resolveGatherArg_sound hΓ hρ hgm hca.2 hdb1 hrb
              have hadd := add_eq_or_of_getLsbD_disjoint av.val bv.val
                (getLsbD_disjoint_of_termsVal htA htB hdj)
              exact ⟨rfl, av.val + bv.val, fun P => by dsimp only [vals]; rw [OpCode.wp_add]; rfl,
                hadd.symm ▸ termsVal_or_disjoint htA htB hdj⟩
  | _ => exact computeSound_none _ (fun _ => rfl)
public theorem computeLetGather_sound {Γ : List Ty} {inVs : List ((t : Ty) × Val t)}
    {ρ : FEnv} {mem : Mem 64} {inD : Nat} {gm : Trie GatherEntry}
    (hΓ : CtxTypes Γ inVs) (hρ : EnvFEnv ρ inD inVs) (hgm : GatherMapOk ρ mem inD gm)
    {as ts : List Ty} (code : OpCode as ts) (args : Tup (Arg K) as) (avs : Tup (Arg Val) as)
    {ge : GatherEntry} (hca : checkArgs Γ args = true) (hda : denoteArgs inVs args = some avs)
    (hc : computeLetGather gm inD code args = some ge) :
    ∃ (h : ts = [.bits ge.bits]) (res : BitVec ge.bits),
      (∀ P : Tup Val ts → Prop, OpCode.wp code (vals avs) P ↔ P (h.symm ▸ (res, ()))) ∧
      TermsVal ρ mem inD ge.bits ge.terms res :=
  computeLetGather_sound_core hΓ hρ hgm code args avs hca hda hc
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
  by_cases hcond : ((ge.terms.length == 2 || ge.terms.length == 4 || ge.terms.length == 8) &&
      decide (8 * ge.terms.length ≤ ge.bits) &&
      ge.terms.all fun t => decide (t.pos < ge.terms.length)) = true
  · rw [ite_eq_left hcond] at hm
    have hcp := (Bool.and_eq_true _ _).mp hcond
    have hcp1 := (Bool.and_eq_true _ _).mp hcp.1
    cases hf0 : ge.terms.find? (fun t => t.pos == 0) with
    | none => rw [hf0] at hm; cases hm
    | some t0 =>
      rw [hf0] at hm; dsimp only at hm
      refine ite_some_elim hm (fun hrange he => ?_) (fun _ h => opt_none_ne_some h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hklt : 8 * ge.terms.length ≤ n := hbits ▸ of_decide_eq_true hcp1.2
      refine ⟨hklt, ?_⟩
      obtain ⟨_, _, _, b0, hbm0⟩ := htv.1 t0 (mem_pos_of_find? hf0).1
      have ha0 : addrEval ρ t0.ak = FKey.fev ρ t0.ptrArg := hbm0.1
      let a0 := FKey.fev ρ t0.ptrArg
      have hterm_at : ∀ j, j < ge.terms.length → ∃ tj,
          ge.terms.find? (fun t => t.pos == j) = some tj ∧
          addrEval ρ tj.ak = a0 + BitVec.ofNat 64 j := by
        intro j hj
        have hjr := List.all_eq_true.1 hrange j (List.mem_range.2 hj)
        cases hfj : ge.terms.find? (fun t => t.pos == j) with
        | none => rw [hfj] at hjr; cases hjr
        | some tj =>
          rw [hfj] at hjr; have hjrp := (Bool.and_eq_true _ _).mp hjr
          refine ⟨tj, rfl, ?_⟩
          dsimp only [addrEval]
          rw [addrBaseEval_eq_of_sameBase ρ hjrp.1, beq_iff_eq.1 hjrp.2, ← BitVec.add_assoc]
          exact congrArg (· + BitVec.ofNat 64 j) ha0
      have hbytes : ∀ j, j < ge.terms.length →
          ∃ b : BitVec 8, loadVal mem (.bits 8) (a0 + BitVec.ofNat 64 j) = some b := by
        intro j hj; obtain ⟨tj, hfj, heval⟩ := hterm_at j hj
        obtain ⟨_, _, _, bj, hbmj⟩ := htv.1 tj (mem_pos_of_find? hfj).1
        exact ⟨bj, heval ▸ hbmj.2⟩
      obtain ⟨w, hwload, hwbit⟩ := loadVal_gather_bits hbytes
      have hweq : w.setWidth n = v := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
        by_cases hiw : i < 8 * ge.terms.length
        · obtain ⟨tj, hfj, heval⟩ := hterm_at (i / 8) (mul8_lt_of_div hiw)
          have ht' := htv.2 i hi; rw [hfj] at ht'
          obtain ⟨bj, hbmj, hvit⟩ := ht'
          have hwb := hwbit i hiw bj (heval ▸ hbmj.2)
          cases hbits; exact hwb.trans hvit.symm
        · rw [bv_getLsbD_of_ge w (Nat.le_of_not_lt hiw)]
          have hlt : ∀ t ∈ ge.terms, t.pos < i / 8 := fun t hm =>
            Nat.lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.1 hcp.2 t hm))
              ((Nat.le_div_iff_mul_le (Nat.succ_pos 7)).mpr
                (Nat.mul_comm ge.terms.length 8 ▸ Nat.le_of_not_lt hiw))
          have ht' := htv.2 i hi; rw [find?_none_of_lt hlt] at ht'
          cases hbits; exact ht'.symm
      exact ⟨w, hwload, fun heq => by subst heq; rwa [BitVec.setWidth_eq] at hweq, hweq⟩
  · rw [ite_eq_right hcond] at hm; cases hm

end OptFlatLoadGather
end LeanQbe.T
